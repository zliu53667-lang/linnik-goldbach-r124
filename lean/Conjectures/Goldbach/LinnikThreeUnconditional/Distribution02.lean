import Conjectures.Goldbach.LinnikThreeUnconditional.Distribution01

-- R124Port.SlabAlmost
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment
variable {A B T : List Slot} {P₀ : Slot} {D₀ : Kind} {δ : ℝ}

set_option maxHeartbeats 1600000 in
def Almost (N k : ℕ) (p : ℕ → Prop) : Prop :=
  ∃ I ⊆ box (16*N), (#I:ℝ) ≤ saving N k ∧ ∀ n ∈ box (16*N), n ∉ I → p n

variable {P₁ P₂ : ℕ → Prop}

set_option maxHeartbeats 1600000 in
theorem Almost.weaken (q : Almost N k P₁) (r : ∀ n ∈ box (16*N), P₁ n → P₂ n) : Almost N k P₂ := by
  obtain ⟨I,s,u,t⟩ := q
  exact ⟨I,s,u,fun i v z => r i v (t _ v z)⟩

set_option maxHeartbeats 1600000 in
theorem Almost.up (q : Almost N k P₁) (e : 1 ≤ Real.log N) (w : j ≤ k) : Almost N j P₁ := by
  obtain ⟨I,s,u,t⟩ := q
  exact ⟨I,s,u.trans (save_mono e w),t⟩

set_option maxHeartbeats 1600000 in
theorem Almost.both (a : Almost N (k+1) P₁) (b : Almost N (k+1) P₂)
    (e : 1 < N) (l : 2 ≤ Real.log N) : Almost N k (fun n => P₁ n ∧ P₂ n) := by
  obtain ⟨I,s,w,r⟩ := a
  obtain ⟨J,t,z,y⟩ := b
  refine ⟨I∪J,union_subset s t,?_,fun n v x => ⟨r n v (fun p => x (mem_union_left _ p)),
    y n v (fun p => x (mem_union_right _ p))⟩⟩
  exact (Nat.cast_le.mpr (card_union_le I J)).trans
    (by rw [Nat.cast_add];exact (add_le_add w z).trans (save_two l e k))

set_option maxHeartbeats 1600000 in
theorem Almost.all (N k) (e : ∀ n ∈ box (16*N), P₁ n) : Almost N k P₁ :=
  ⟨∅,empty_subset _,by simpa using save_nn N k,fun n v _ => e n v⟩

set_option maxHeartbeats 1600000 in
def Away (δ : ℝ) (s n : ℕ) :=
  ∀ d : ℕ, d ∣ n → s < d → (1+8192*δ)*s < (d:ℝ)
set_option maxHeartbeats 1600000 in
def Steady (δ : ℝ) (s t n : ℕ) := Away δ s n ∧ Away δ t n

set_option maxHeartbeats 1600000 in
theorem Away.dvd (z : Away δ s n) (d : m ∣ n) : Away δ s m :=
  fun i r => z i (r.trans d)
set_option maxHeartbeats 1600000 in
theorem Steady.dvd (z : Steady δ s t n) (d : m ∣ n) : Steady δ s t m :=
  ⟨z.1.dvd d,z.2.dvd d⟩

set_option maxHeartbeats 1600000 in
theorem Away.stable (h : Away δ s n) (v : m ≤ n) (y : (n:ℝ) ≤ (1+8192*δ)*m) :
    s < m ↔ s < n := by
  refine ⟨fun b => b.trans_le v,fun b => ?_⟩
  by_contra! g
  have p : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt b
  have l : 0 ≤ 1+8192*δ := by
    by_contra! r
    exact (p.trans_le y).not_ge (mul_nonpos_of_nonpos_of_nonneg r.le (by positivity))
  exact (h n (dvd_refl _) b).not_ge (y.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr g) l))

set_option maxHeartbeats 1600000 in
theorem Steady.stable (h : Steady δ s t n) (v : m ≤ n) (y : (n:ℝ) ≤ (1+8192*δ)*m) :
    m ∈ Ioc s t ↔ n ∈ Ioc s t := by
  rw [mem_Ioc,mem_Ioc,h.1.stable v y,←not_lt,←not_lt (a:=t),h.2.stable v y]

set_option maxHeartbeats 1600000 in
theorem away_count (h : 0 ≤ δ) (s N) :
    (#{n ∈ box (16*N) | ¬Away δ s n}:ℝ) ≤ 131072 * δ * N := by
  by_cases p : s = 0
  · have u (n : ℕ) : Away δ s n := by
      intro d _ r
      rw [p,Nat.cast_zero,mul_zero]
      exact Nat.cast_pos.mpr (Nat.zero_lt_of_lt r)
    simp [u]
    positivity
  let t := ⌊(1+8192*δ)*s⌋₊
  let E (d : ℕ) := {n ∈ box (16*N) | d ∣ n}
  have g : {n ∈ box (16*N) | ¬Away δ s n} ⊆ (Ioc s t).biUnion E := by
    intro n v
    obtain ⟨e,z⟩ := mem_filter.mp v
    unfold Away at z
    push Not at z
    obtain ⟨i,r,b,q⟩ := z
    exact mem_biUnion.mpr ⟨i,mem_Ioc.mpr ⟨b,Nat.le_floor q⟩,mem_filter.mpr ⟨e,r⟩⟩
  have u : s ≤ t := Nat.le_floor (le_mul_of_one_le_left (by positivity)
    (by have := mul_nonneg (by norm_num : (0:ℝ) ≤ 8192) h;linarith))
  have z : (t:ℝ) ≤ (1+8192*δ)*s := Nat.floor_le (by positivity)
  have y := Nat.pos_of_ne_zero p
  refine (Nat.cast_le.mpr ((card_le_card g).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ Ioc s t, 16*(N:ℝ)/s := by
      refine sum_le_sum fun i q => ?_
      have a := (mem_Ioc.mp q).1
      have b := Bad.multiples (X:=16*N) (I:=box (16*N)) (fun _ r => mem_Icc.mp r) i (y.trans a)
      push_cast at b
      exact b.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr a.le))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub u,←mul_div_assoc,
        div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg N)]

set_option maxHeartbeats 1600000 in
theorem away (p : 1 < N) (l : 131072 ≤ Real.log N) (w : k+1 ≤ j) (s : ℕ) :
    Almost N k (Away (delta N j) s) := by
  have y := pos p
  have z := away_count (δ:=delta N j) (by unfold delta;positivity) s N
  refine ⟨_,filter_subset _ _,z.trans ?_,fun n v e => by
    by_contra h;exact e (mem_filter.mpr ⟨v,h⟩)⟩
  have r := save_mono (N:=N) (by linarith : 1 ≤ Real.log N) w
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left r y.le).trans_eq
    (by simpa only [pow_one] using power_balance p 1 k))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l (save_nn N j))
  rw [delta,saving,div_eq_mul_inv]
  exact le_of_eq (by ring)

set_option maxHeartbeats 1600000 in
theorem steady (p : 1 < N) (l : 131072 ≤ Real.log N) (w : k+2 ≤ j) (s t : ℕ) :
    Almost N k (Steady (delta N j) s t) :=
  (away p l w s).both (away p l w t) p (by linarith)

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabSquares
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment
variable {A B T : List Slot} {P₀ : Slot} {D₀ : Kind} {δ : ℝ}

set_option maxHeartbeats 1600000 in
def Clean (Z n : ℕ) : Prop := ∀ p > Z, ¬ p^2 ∣ n

set_option maxHeartbeats 1600000 in
theorem Clean.dvd (h : Clean Z n) (v : m ∣ n) : Clean Z m :=
  fun p y e => h p y (e.trans v)

set_option maxHeartbeats 1600000 in
theorem Clean.free (h : Clean Z n) (p : 0 < n) (g : Model.rough Z 1 1 n) :
    Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q a r
  have e := ((Wedge.all_factors p).mp g) q a ((dvd_mul_right _ _).trans r)
  exact h q (by simpa using e) (by rwa [sq])

set_option maxHeartbeats 1600000 in
theorem clean_count (z : 0 < Z) (N) :
    (#{n ∈ box (16*N) | ¬Clean Z n}:ℝ) ≤ 16*(N:ℝ)/Z * level N := by
  let E (i : ℕ) := {n ∈ box (16*N) | Z < i ∧ i^2 ∣ n}
  have g : {n ∈ box (16*N) | ¬Clean Z n} ⊆ (box (16*N)).biUnion E := by
    intro n v
    obtain ⟨a,b⟩ := mem_filter.mp v
    unfold Clean at b
    push Not at b
    obtain ⟨p,r,w⟩ := b
    obtain ⟨m,l⟩ := mem_Icc.mp a
    have q := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) p).trans (Nat.le_of_dvd m w)
    exact mem_biUnion.mpr ⟨p,mem_Icc.mpr ⟨z.trans r,q.trans l⟩,mem_filter.mpr ⟨a,r,w⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card g).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (TypeOne.harmonic (16*N))
    (by positivity : 0 ≤ 16*(N:ℝ)/Z))
  rw [mul_sum]
  refine sum_le_sum fun i a => ?_
  by_cases e : Z < i
  · have u := z.trans e
    have b := Bad.multiples (I:=box (16*N)) (X:=16*N) (fun _ t => mem_Icc.mp t)
      (i^2) (by positivity)
    simp only [E,e,true_and]
    push_cast at b
    refine b.trans ?_
    rw [←div_eq_mul_inv,div_div,sq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e.le) (by positivity))
  simp only [E,e,false_and,filter_false,card_empty,Nat.cast_zero]
  positivity

set_option maxHeartbeats 1600000 in
theorem clean_event (k : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ {H}, Scale N H →
    Almost N k (Clean (Moving.limit H)) := by
  filter_upwards [cutoff_event (k+2),log_event 100] with N t l H e
  have b := t e
  have y := pos e.big
  have z : (0:ℝ) < Moving.limit H := lt_of_lt_of_le (by positivity) b
  have q := clean_count (Nat.cast_pos.mp z) N
  refine ⟨_,filter_subset _ _,q.trans ?_,fun n g v => by
    by_contra w;exact v (mem_filter.mpr ⟨g,w⟩)⟩
  rw [saving,div_mul_eq_mul_div,div_le_div_iff₀ z (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (by positivity))
  rw [pow_add]
  have w := level_top e.big (by linarith)
  have d : 16 * level N ≤ Real.log N^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right d (by positivity : 0 ≤ (N:ℝ)*Real.log N^k)]

set_option maxHeartbeats 1600000 in
theorem clean_lambda (e : Clean Z n) (p : Z < n) :
    strip Z vonMangoldt n = Real.log n * realPrime n := by
  have u := Nat.zero_lt_of_lt p
  rw [strip_value,prime_val]
  by_cases v : n.Prime
  · have a : Model.rough Z 1 1 n := by
      rw [Wedge.all_factors u]
      intro d f b; rw [(Nat.prime_dvd_prime_iff_eq f v).mp b,pow_one,pow_one];exact p
    rw [ite_eq_left a,ite_eq_left v,vonMangoldt_apply_prime v,mul_one]
  rw [ite_eq_right v,mul_zero]
  split
  · rename_i g
    by_contra h
    obtain ⟨q,i,y,r,rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp h)
    have m : 2 ≤ i := by
      by_contra! a
      rw [show i=1 by omega,pow_one] at v
      contradiction
    have t := (Nat.squarefree_iff_prime_squarefree.mp (e.free u g)) q y
    exact t (by rw [←sq];exact pow_dvd_pow q m)
  rfl

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabSelect
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment
variable {A B T : List Slot} {P₀ : Slot} {D₀ : Kind} {δ : ℝ}
namespace Pack
variable {D E : Pack} {r₁ r₂ d₁ d₂ l₁ l₂ : ℕ}

set_option maxHeartbeats 1600000 in
def selector (s t : ℕ) (T : List Slot) : ℝ := if lo T ∈ Ioc s t then 1 else 0
set_option maxHeartbeats 1600000 in
def select (s t : ℕ) (D : Pack) := D.modify (selector s t)

set_option maxHeartbeats 1600000 in
theorem Stats.select (v : Stats N H δ l r d D) (s t) :
    Stats N H δ l r d (D.select s t) := by
  refine v.modify (fun A => ?_)
  unfold selector;split <;> norm_num

set_option maxHeartbeats 1600000 in
theorem Stats.stable (v : Stats N H δ l r d D) (u : l ≤ 12) (p : Tiny δ)
    (g : Steady δ s t n) (i) (b : i ∈ D.support) (z : val H N (D.terms i) n ≠ 0) :
    lo (D.terms i) ∈ Ioc s t ↔ n ∈ Ioc s t := by
  obtain ⟨a,h⟩ := v.allowed i b
  obtain ⟨c,y,_⟩ := val_span z
  exact g.stable c ((Nat.cast_le.mpr y).trans (a.ranged (h.trans u) p))

set_option maxHeartbeats 1600000 in
theorem Stats.accurate (v : Stats N H δ l r d D) (u : l ≤ 12) (p : Tiny δ)
    (g : Steady δ s t n) :
    (D.select s t).eval H N n = short s t (D.eval H N) n := by
  have w : ∀ i ∈ D.support, val H N (D.terms i) n ≠ 0 →
      selector s t (D.terms i) = if n ∈ Ioc s t then 1 else 0 := by
    intro i b z
    simp only [selector,v.stable u p g i b z]
  rw [Pack.select,D.local_exact H N n _ _ w,short_apply]
  split <;> simp

set_option maxHeartbeats 1600000 in
theorem Stats.fee_pay (v : Stats N H δ l r d D) (u : l ≤ 12) (p : Tiny δ)
    (e : Scale N H) (a : H ≤ 16*s) (b : 2*t ≤ H)
    (h : Sweep R H c (k+d)) :
    ‖pay R c ((D.select s t).eval H N)‖ ≤ saving N k := by
  rw [Pack.select,eval,pay_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right v.outer (save_nn N (k+d)))
    (power_balance e.big d k).le)
  rw [fee,sum_mul]
  refine sum_le_sum fun i q => ?_
  change ‖pay R c ((D.coeff i*selector s t (D.terms i)) • val H N (D.terms i))‖ ≤ _
  rw [pay_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,selector]
  split
  · rename_i w
    obtain ⟨y,z⟩ := mem_Ioc.mp w
    obtain ⟨g,j⟩ := v.allowed i q
    have r := g.width (j.trans u) p
    have hh := e.large
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (h p ⟨g,j.trans u,by omega,by omega⟩) (abs_nonneg _)
  rw [mul_zero,abs_zero,zero_mul]
  exact mul_nonneg (abs_nonneg _) (save_nn _ _)

end Pack

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabPrime
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment
variable {A B T : List Slot} {P₀ : Slot} {D₀ : Kind} {δ : ℝ}
namespace Pack
variable {D E : Pack} {r₁ r₂ d₁ d₂ l₁ l₂ : ℕ}

set_option maxHeartbeats 1600000 in
def adj (n : ℕ) := (max 1 (Real.log n))⁻¹

set_option maxHeartbeats 1600000 in
theorem adj_nn (n) : 0 ≤ adj n := inv_nonneg.mpr (zero_le_one.trans (le_max_left _ _))
set_option maxHeartbeats 1600000 in
theorem adj_le (n) : adj n ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
set_option maxHeartbeats 1600000 in
theorem adj_exact (h : 4 ≤ n) : adj n * Real.log n = 1 := by
  have u := Real.log_le_log (by norm_num : (0:ℝ) < 4)
    (show (4:ℝ) ≤ n by exact_mod_cast h)
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow,Nat.cast_ofNat] at u
  have v : 1 ≤ Real.log n := by linarith [Real.log_two_gt_d9]
  rw [adj,max_eq_right v,inv_mul_cancel₀ (zero_lt_one.trans_le v).ne']

set_option maxHeartbeats 1600000 in
theorem adj_lip (p : 0 < m) (q : m ≤ n) (e : (n:ℝ) ≤ (1+ε)*m) :
    |adj m - adj n| ≤ ε := by
  have r : (0:ℝ) < m := by positivity
  have u := Real.log_le_log r (Nat.cast_le.mpr q)
  have z : 0 < (n:ℝ) := r.trans_le (Nat.cast_le.mpr q)
  have w := Real.log_le_sub_one_of_pos (div_pos z r)
  rw [Real.log_div z.ne' r.ne'] at w
  have h := (div_le_iff₀ r).mpr e
  let a := max 1 (Real.log m)
  let b := max 1 (Real.log n)
  have l : 1 ≤ a := le_max_left _ _
  have t : a ≤ b := max_le_max le_rfl u
  have g : b-a ≤ ε := by
    have d : Real.log m ≤ a := le_max_right _ _
    unfold b
    rcases max_choice (1:ℝ) (Real.log n) with y|y <;> rw [y] <;> linarith
  have j := zero_lt_one.trans_le l
  have i := j.trans_le t
  change |a⁻¹-b⁻¹| ≤ ε
  have i₀ : b⁻¹ ≤ a⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le j t
  rw [abs_of_nonneg (sub_nonneg.mpr i₀),inv_sub_inv j.ne' i.ne']
  exact (div_le_self (sub_nonneg.mpr t) (one_le_mul_of_one_le_of_one_le l (l.trans t))).trans g

set_option maxHeartbeats 1600000 in
def adjusted (s t : ℕ) (T : List Slot) := selector s t T * adj (lo T)
set_option maxHeartbeats 1600000 in
def patch (H N j s t : ℕ) := (lambda H N j).modify (adjusted s t)

set_option maxHeartbeats 1600000 in
theorem patch_stats (e : Scale N H) (v : 100 ≤ Real.log N) (j s t) :
    Stats N H (delta N j) 6 5 (budget j) (patch H N j s t) := by
  refine (lambda_stats e v j).modify fun T => ?_
  rw [adjusted,selector,abs_mul,abs_of_nonneg (adj_nn _)]
  split
  · simpa using adj_le (lo T)
  simp

set_option maxHeartbeats 1600000 in
def primeBand (s t : ℕ) : AF := short s t realPrime

set_option maxHeartbeats 1600000 in
theorem primeBand_bound (s t : ℕ) : Bound 0 (primeBand s t) := by
  intro n
  rw [primeBand,short_apply,prime_val,pow_zero]; split_ifs <;> simp

set_option maxHeartbeats 1600000 in
theorem patch_diff (e : Scale N H) (v : 100 ≤ Real.log N) (p : Tiny (delta N j))
    (l : 4 ≤ Moving.limit H) (z : Moving.limit H ≤ s)
    (b : 0 < n) (u : n ≤ H) (c : Clean (Moving.limit H) n) (w : Steady (delta N j) s t n) :
    |(patch H N j s t).eval H N n - primeBand s t n| ≤
      8192*delta N j*(Real.log N^5*tau n^5) := by
  let x := if n ∈ Ioc s t then adj n else 0
  have q := lambda_stats e v j
  have y : 0 ≤ 8192*delta N j := mul_nonneg (by norm_num) p.1
  have r : x * (lambda H N j).eval H N n = primeBand s t n := by
    rw [primeBand,short_apply]
    by_cases h : n ∈ Ioc s t
    · have g := z.trans_lt (mem_Ioc.mp h).1
      rw [lambda_value e _ u,clean_lambda c g,ite_eq_left h]
      unfold x
      rw [ite_eq_left h,←mul_assoc,adj_exact (l.trans g.le),one_mul]
    simp [x,h]
  rw [←r]
  refine ((lambda H N j).local_change H N n (adjusted s t) x _ y ?_).trans
    (mul_le_mul_of_nonneg_left (q.inner n b) y)
  intro i f h
  have a := q.stable (by decide) p w i f h
  simp only [adjusted,selector,a,x]
  split
  · rw [one_mul]
    have k := q.allowed i f
    exact adj_lip (lo_pos _) (val_span h).1 ((Nat.cast_le.mpr (val_span h).2.1).trans
      (k.1.ranged (k.2.trans (by decide)) p))
  simpa using y

end Pack

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabTwin
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment
variable {A B T : List Slot} {P₀ : Slot} {D₀ : Kind} {δ : ℝ}
namespace Pack
variable {D E : Pack} {r₁ r₂ d₁ d₂ l₁ l₂ : ℕ}

set_option maxHeartbeats 1600000 in
def charge (N n : ℕ) := Real.log N^5*tau n^5
set_option maxHeartbeats 1600000 in
def toll (N n : ℕ) := Real.log N^10*tau n^11

set_option maxHeartbeats 1600000 in
theorem charge_nn (N n) : 0 ≤ charge N n :=
  mul_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _) (pow_nonneg (tau_nn _) _)
set_option maxHeartbeats 1600000 in
theorem toll_nn (N n) : 0 ≤ toll N n :=
  mul_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _) (pow_nonneg (tau_nn _) _)

set_option maxHeartbeats 1600000 in
theorem charge_le (l : 1 ≤ Real.log N) (p : 0 < n) : charge N n ≤ toll N n :=
  mul_le_mul (pow_le_pow_right₀ l (by decide))
    (pow_le_pow_right₀ (tau_ge p) (by decide)) (pow_nonneg (tau_nn _) _)
    (pow_nonneg (zero_le_one.trans l) _)

set_option maxHeartbeats 1600000 in
theorem charge_bound (v : Stats N H δ 6 5 d D) (p : 0 < i) (u : i ∣ n) (q : 0 < n) :
    |D.eval H N i| ≤ charge N n := by
  refine ((mass_bound H N D i).trans (v.inner _ p)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tau_nn _) (tau_mono u q) _)
    (pow_nonneg (Real.log_natCast_nonneg N) _)

set_option maxHeartbeats 1600000 in
theorem pair_diff {x y f g z : ℝ} (h : |x-f| ≤ z*C) (e : |y-g| ≤ z*C)
    (u : |x| ≤ C) (v : |g| ≤ C) :
    |x*y-f*g| ≤ 2*z*C^2 := by
  have b := (abs_nonneg x).trans u
  have a := (abs_nonneg _).trans e
  rw [show x*y-f*g = (x-f)*g+x*(y-g) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h v (abs_nonneg _) a)
    (mul_le_mul u e (abs_nonneg _) b)).trans_eq (by ring)

set_option maxHeartbeats 1600000 in
theorem charge_diff (e : Scale N H) (v : 100 ≤ Real.log N) (p : Tiny (delta N j))
    (l : 4 ≤ Moving.limit H) (z : Moving.limit H ≤ s)
    (h : i ∈ n.divisors) (u : n ≤ H) (c : Clean (Moving.limit H) n) (w : Steady (delta N j) s t n) :
    |(patch H N j s t).eval H N i - primeBand s t i| ≤ 8192*delta N j*charge N n := by
  obtain ⟨r,_,m,_⟩ := dvd_part h
  have d := (Nat.mem_divisors.mp h).1
  exact (patch_diff e v p l z r ((Nat.divisor_le h).trans u) (c.dvd d) (w.dvd d)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (tau_nn _) m _) (pow_nonneg (Real.log_natCast_nonneg N) _))
        (mul_nonneg (by norm_num) p.1))

set_option maxHeartbeats 1600000 in
theorem twin_diff (e : Scale N H) (v : 100 ≤ Real.log N) (p : Tiny (delta N j))
    (l : 4 ≤ Moving.limit H) (z : Moving.limit H ≤ s) (r : Moving.limit H ≤ m)
    (b : 0 < n) (u : n ≤ H) (c : Clean (Moving.limit H) n)
    (w : Steady (delta N j) s t n) (f : Steady (delta N j) m k n) :
    |((patch H N j s t).times (patch H N j m k)).eval H N n -
      (primeBand s t*primeBand m k) n| ≤ 16384*delta N j*toll N n := by
  rw [eval_times,conv,conv,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have g (i) (a : i ∈ n.divisors) :
      |(patch H N j s t).eval H N i * (patch H N j m k).eval H N (n/i) -
         primeBand s t i * primeBand m k (n/i)| ≤ 2*(8192*delta N j)*charge N n^2 := by
    obtain ⟨q,y⟩ := Nat.mem_divisors.mp a
    have d := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd q,y⟩
    refine pair_diff (charge_diff e v p l z a u c w) (charge_diff e v p l r d u c f)
      (charge_bound (patch_stats e v j s t) (dvd_part a).1 q b) ?_
    exact (primeBand_bound m k _).trans (by
      rw [pow_zero]
      unfold charge
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith : 1 ≤ Real.log N))
        (one_le_pow₀ (tau_ge b)))
  refine (sum_le_sum g).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  unfold charge toll tau
  ring

end Pack

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabShape
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment
variable {A B T : List Slot} {P₀ : Slot} {D₀ : Kind} {δ : ℝ}
namespace Pack
variable {D E : Pack} {r₁ r₂ d₁ d₂ l₁ l₂ : ℕ}

set_option maxHeartbeats 1600000 in
inductive Shape (H : ℕ) : AF → Prop
  | one (s t : ℕ) (h : Moving.limit H ≤ s) : Shape H (primeBand s t)
  | two (s t m k : ℕ) (h : Moving.limit H ≤ s) (v : Moving.limit H ≤ m) :
      Shape H (primeBand s t * primeBand m k)

set_option maxHeartbeats 1600000 in
theorem Shape.bound (v : Shape H F) : Bound 11 F := by
  cases v with
  | one s t _ => exact (primeBand_bound s t).up (by decide)
  | two s t m k _ _ => exact ((primeBand_bound s t).mul (primeBand_bound m k)).up (by decide)

set_option maxHeartbeats 1600000 in
def Matches (N H j : ℕ) (F : AF) (D : Pack) (n : ℕ) : Prop :=
  n ≤ H → |D.eval H N n-F n| ≤ 16384*delta N j*toll N n

set_option maxHeartbeats 1600000 in
theorem Shape.approximate (v : Shape H F) (e : Scale N H) (l : 131072 ≤ Real.log N)
    (b : 4 ≤ Moving.limit H) (c : Almost N (k+3) (Clean (Moving.limit H)))
    (d : k+5 ≤ j) :
    ∃ D : Pack, Stats N H (delta N j) 12 10 (2*budget j) D ∧
      Almost N (k+1) (Matches N H j F D) := by
  have y : 100 ≤ Real.log N := by linarith
  have q : 1 ≤ Real.log N := by linarith
  have w : 2 ≤ Real.log N := by linarith
  have a := delta_tiny (by linarith : 32768 ≤ Real.log N) (by omega : 1 ≤ j)
  cases v with
  | one s t h =>
    refine ⟨patch H N j s t,(patch_stats e y j s t).up q (by decide) (by decide) (by omega),?_⟩
    have g := c.both (steady e.big l d s t) e.big w
    refine (g.up q (show k+1 ≤ k+2 by omega)).weaken (fun n p x u => ?_)
    have r : 0 < n := (mem_Icc.mp p).1
    refine (patch_diff e y a b h r u x.1 x.2).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) a.1)
      (charge_le q r) (charge_nn N n) (mul_nonneg (by norm_num) a.1)
  | two s t m i h r =>
    refine ⟨(patch H N j s t).times (patch H N j m i),?_,?_⟩
    · rw [two_mul]
      exact (patch_stats e y j s t).times (patch_stats e y j m i)
    have g := c.both (steady e.big l d s t) e.big w
    have z := g.both (steady e.big l (by omega : k+2+2 ≤ j) m i) e.big w
    exact z.weaken (fun n p x u => twin_diff e y a b h r (mem_Icc.mp p).1 u x.1.1 x.1.2 x.2)

set_option maxHeartbeats 1600000 in
theorem toll_pay (l : 131072 ≤ Real.log N) (b : k+11 ≤ j) (n : ℕ) :
    (16384*delta N j*toll N n)*Real.log N^k ≤ tau n^11 := by
  have y : 1 ≤ Real.log N := by linarith
  have p := zero_lt_one.trans_le y
  have u : 16384*Real.log N^10*Real.log N^k ≤ Real.log N^j := by
    refine le_trans ?_ (pow_le_pow_right₀ y b)
    rw [pow_add,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right (by linarith : 16384 ≤ Real.log N)
      (by positivity : 0 ≤ Real.log N^10*Real.log N^k)]
  have z := mul_le_mul_of_nonneg_right u (pow_nonneg (tau_nn n) 11)
  unfold toll delta
  field_simp
  linarith only [z]

set_option maxHeartbeats 1600000 in
theorem Stats.pay_noise (v : Stats N H (delta N j) 12 10 d D) (g : Bound 11 F)
    (l : 131072 ≤ Real.log N) (p : 0 < n) :
    |D.eval H N n - F n| ≤ Real.log N^11*tau n^11 := by
  have t := tau_nn n
  have y : 1 ≤ Real.log N := by linarith
  have z := one_le_pow₀ y (n:=10)
  have m := (mass_bound H N D n).trans (v.inner n p)
  refine (abs_sub _ _).trans ((add_le_add m (g n)).trans ?_)
  rw [pow_succ' (Real.log N) 10]
  have r : Real.log N^10+1 ≤ Real.log N*Real.log N^10 := by nlinarith
  rw [show (12-1:ℕ)=11 from rfl]
  linarith only [mul_le_mul_of_nonneg_right r (pow_nonneg t 11)]

set_option maxHeartbeats 1600000 in
theorem Shape.truncate (v : Shape H F) (e : Scale N H) (l : 131072 ≤ Real.log N)
    (b : 4 ≤ Moving.limit H) (c : Almost N (k+3) (Clean (Moving.limit H)))
    (d : k+11 ≤ j) (u : 2*t ≤ H) (s : ℕ) :
    ∃ D : Pack, Stats N H (delta N j) 12 10 (2*budget j) D ∧
     Noise N 11 11 k ((D.select s t).eval H N - short s t F) := by
  obtain ⟨D,g,a⟩ := v.approximate e l b c (by omega : k+5 ≤ j)
  have f := a.both (steady e.big l (by omega : k+1+2 ≤ j) s t) e.big (by linarith)
  obtain ⟨I,h,y,q⟩ := f
  refine ⟨D,g,fun n p => ?_,I,h,y,fun n w r _ => ?_⟩
  · rw [sub_apply]
    exact (g.select s t).pay_noise (v.bound.short s t) l (mem_Icc.mp p).1
  obtain ⟨m,z⟩ := q n w r
  rw [sub_apply,g.accurate le_rfl (delta_tiny (by linarith) (by omega)) z,short_apply,short_apply]
  split
  · rename_i k₁
    have q₁ := (mem_Ioc.mp k₁).2
    exact (mul_le_mul_of_nonneg_right (m (by omega))
      (pow_nonneg (Real.log_natCast_nonneg N) k)).trans (toll_pay l d n)
  rw [sub_zero,abs_zero,zero_mul]
  exact pow_nonneg (tau_nn _) _

set_option maxHeartbeats 1600000 in
def OnBand (R : Beam N a) (H c k : ℕ) :=
  ∀ {s t}, H ≤ 16*s → 2*t ≤ H → ∀ {F}, Shape H F →
    ‖pay R c (short s t F)‖ ≤ saving N k

set_option maxHeartbeats 1600000 in
theorem band_event (k : ℕ) :
    ∃ d, ∀ᶠ N : ℕ in atTop, ∀ {a : ℤ}, a ≠ 0 → a.natAbs ≤ N →
    ∀ (R : Beam N a), Medium R d → ∀ {H}, Scale N H → ∀ {c}, c ∈ units W →
      OnBand R H c k := by
  obtain ⟨b,f⟩ := noise_card (k+1) 11 11
  let j := b+11
  obtain ⟨d,g⟩ := sweep_event (k+1+2*budget j)
  refine ⟨d,?_⟩
  filter_upwards [f,g,log_event 131072,clean_event (b+3),cutoff_event 1]
    with N y z l a w r v e R h H u c p s t r₀ v₀ F o
  have q := w u
  rw [pow_one] at q
  have x : 4 ≤ Moving.limit H := by exact_mod_cast
    (show (4:ℝ) ≤ Moving.limit H by linarith)
  obtain ⟨D,hD,gD⟩ := o.truncate u l x (a u) (le_refl j) v₀ s
  have m := y e R c _ gD
  rw [pay_sub,norm_sub_rev] at m
  have t₀ := hD.fee_pay le_rfl (delta_tiny (by linarith) (by unfold j;omega)) u r₀ v₀
    (z v e R h u p)
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add m t₀).trans (save_two (by linarith) u.big k))

end Pack

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabOuter
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment
variable {A B T : List Slot} {P₀ : Slot} {D₀ : Kind} {δ : ℝ}

set_option maxHeartbeats 1600000 in
theorem outer_small (p : 1 < N) (h : 1000000000 ≤ Real.log N) (r : H ≤ 16*N)
    (z : ∃ j : ℕ, H = 2^j) (v : ¬Scale N H) : (H:ℝ) ≤ (N:ℝ)^(0.99999998:ℝ) := by
  have a : (1:ℝ) ≤ N := by exact_mod_cast p.le
  by_cases g : 1 < H
  case neg =>
    exact (show (H:ℝ) ≤ 1 by exact_mod_cast (le_of_not_gt g)).trans
      (Real.one_le_rpow a (by norm_num))
  have w := Real.log_le_log (by exact_mod_cast (show 0 < H by omega) : (0:ℝ) < H)
    (Nat.cast_le.mpr r)
  have l : (0:ℝ) < N := zero_lt_one.trans_le a
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) l.ne',
    show (16:ℝ)=2^4 by norm_num,Real.log_pow,Nat.cast_ofNat] at w
  rw [Real.rpow_def_of_pos l,←Real.log_le_iff_le_exp (by
    exact_mod_cast (show 0 < H by omega))]
  by_contra! y
  exact v ⟨⟨p,g,by linarith only [h,w,Real.log_two_lt_d9],by linarith only [h,y],
    by linarith only [h,y,Real.log_two_lt_d9]⟩,z,r⟩

set_option maxHeartbeats 1600000 in
theorem small_bands (k j : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {a : ℤ}, a.natAbs ≤ N → ∀ (R : Beam N a) (c : ℕ) {F : AF},
      (∀ n ∈ box N, |F n| ≤ Real.log N*tau n^j) →
      ∀ {H}, H ≤ 16*N → (∃ i : ℕ, H=2^i) → ¬Scale N H →
      ∀ {s t : ℕ}, t ≤ H → t ≤ N → ‖pay R c (short s t F)‖ ≤ saving N k := by
  obtain ⟨b,z⟩ := noise_card k j 1
  filter_upwards [z,small_event 0 0.99999998 (by norm_num) b,
    log_event 1000000000,eventually_gt_atTop 1] with N v e l p a h R c F r H m w u s t y d
  rw [pow_zero,mul_one] at e
  apply v h R c
  refine ⟨fun i _ => ?_,box H,fun i g => mem_Icc.mpr ⟨(mem_Icc.mp g).1,
    (mem_Icc.mp g).2.trans m⟩,?_,fun i b g _ => ?_⟩
  · rw [short_apply,pow_one]
    split
    · rename_i a
      exact r i (mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp a).1,(mem_Ioc.mp a).2.trans d⟩)
    rw [abs_zero]
    exact mul_nonneg (pos p).le (pow_nonneg (tau_nn _) _)
  · rw [card_box]
    exact (outer_small p l m w u).trans e
  rw [short_apply,ite_eq_right (fun z => g (mem_Icc.mpr ⟨(mem_Icc.mp b).1,
    (mem_Ioc.mp z).2.trans y⟩)),abs_zero,zero_mul]
  exact pow_nonneg (tau_nn _) _

set_option maxHeartbeats 1600000 in
def On (R : Beam N a) (H c k : ℕ) (F : AF) :=
  ∀ {s t}, H ≤ 16*s → 2*t ≤ H → t ≤ N → ‖pay R c (short s t F)‖ ≤ saving N k

set_option maxHeartbeats 1600000 in
def SegmentLaw (A : ℕ → AF) :=
  ∀ k, ∃ d, ∀ᶠ N : ℕ in atTop, ∀ {a : ℤ}, a ≠ 0 → a.natAbs ≤ N →
    ∀ (R : Beam N a), Medium R d → ∀ {H}, Scale N H → ∀ {c}, c ∈ units W →
      On R H c k (A N)

open Wedge (last edge sectionAt) in
set_option maxHeartbeats 1600000 in
theorem edge_top (p : 0 < m) (v : i ∈ range (Wedge.last m)) :
    edge m i = 2^i-1 ∧ edge m (i+1) ≤ m ∧ edge m (i+1) ≤ 2^(i+1) ∧ 2^i ≤ m := by
  have w := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show i ≤ Nat.log 2 m from Nat.le_of_lt_succ (mem_range.mp v))).trans
    (Nat.pow_log_le_self _ p.ne')
  have z : 0 < (2:ℕ)^i := by positivity
  unfold edge;omega

set_option maxHeartbeats 1600000 in
theorem interval_score (R : Beam N a) (c : ℕ) (F : AF) (v : t ≤ 16*N) (s : ℕ) :
    pay R c (short s t F) = ∑ n ∈ Ioc s t, (F n:ℂ)*residue R c n := by
  unfold pay
  rw [score_eq (fun i g => (short_mem g).1) (fun i r =>
    (mem_Ioc.mp (short_mem r).1).2.trans v)]
  exact sum_congr rfl fun i h => by rw [short_apply,ite_eq_left h]

set_option maxHeartbeats 1600000 in
theorem sum_split (R : Beam N a) (c : ℕ) (F : AF) (w : ℕ → ℝ)
    (b : ∀ i, 0 < i → F i = w i) (d : t ≤ N) :
    SumAP R t c w = ∑ i ∈ range (Wedge.last t),
      pay R c (short (Wedge.edge t i) (Wedge.edge t (i+1)) F) := by
  have y : SumAP R t c w = ∑ i ∈ box t, (F i:ℂ)*residue R c i := by
    rw [SumAP,sum_filter]
    refine sum_congr rfl fun i u => ?_
    rw [b i (mem_Icc.mp u).1,residue]
    split <;> simp
  rw [y,Wedge.split_at]
  refine sum_congr rfl fun i _ => ?_
  have r : Wedge.edge t (i+1) ≤ 16*N :=
    (min_le_right _ _).trans (by omega : t ≤ 16*N)
  exact (interval_score R c F r _).symm

variable {A₀ : ℕ → AF} {ν : ℕ → ℕ → ℝ}

set_option maxHeartbeats 1600000 in
theorem SegmentLaw.law (p : SegmentLaw A₀) (b : ∀ N i, 0 < i → A₀ N i = ν N i)
    (j : ℕ) (w : ∀ᶠ N : ℕ in atTop, ∀ i ∈ box N, |A₀ N i| ≤ Real.log N*tau i^j) :
    Law ν := by
  intro k
  obtain ⟨d,g⟩ := p (k+2)
  refine ⟨d,?_⟩
  filter_upwards [g,small_bands (k+2) j,w,log_event 100,eventually_gt_atTop 1]
    with N h u a₀ l n a v y R m t z c f
  by_cases r : t=0
  · simp [SumAP,r,box,save_nn]
  rw [sum_split R c _ _ (b N) z]
  have s (i) (x : i ∈ range (Wedge.last t)) :
      ‖pay R c (short (Wedge.edge t i) (Wedge.edge t (i+1)) (A₀ N))‖ ≤ saving N (k+2) := by
    obtain ⟨e,g,j,w⟩ := edge_top (Nat.pos_of_ne_zero r) x
    have a₁ : 2^(i+3) ≤ 16*N := by rw [pow_add];omega
    have a₂ : 2*Wedge.edge t (i+1) ≤ 2^(i+3) := by
      rw [pow_succ] at j
      rw [pow_add];omega
    by_cases q : Scale N (2^(i+3))
    · have d : 2^(i+3) ≤ 16*Wedge.edge t i := by
        have o : (1024:ℝ) ≤ ↑(2^(i+3):ℕ) := by
          simpa only [Real.rpow_one] using scale_const q (x:=1) (by norm_num)
        have v : 1024 ≤ 2^(i+3) := by exact_mod_cast o
        rw [e,pow_add];rw [pow_add] at v;omega
      exact h v y R m q f d a₂ (g.trans z)
    exact u y R c a₀ a₁ ⟨_,rfl⟩ q (by omega) (g.trans z)
  refine (norm_sum_le _ _).trans ((sum_le_sum s).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_range,Wedge.last,Nat.cast_add,Nat.cast_one]
  have q := levels n l (by omega : t ≤ 16*N)
  have e : (Nat.log 2 t:ℝ)+1 ≤ Real.log N^2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right e (save_nn _ _)).trans_eq (power_balance n 2 k)

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabActual
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}
open Narrow.Placement Goldbach.Dyadic2k.HighModulus
open Moment
variable {A B T : List Slot} {P₀ : Slot} {D₀ : Kind} {δ : ℝ}

open Pack

set_option maxHeartbeats 1600000 in
theorem cutoff_below (e : Scale N H) (v : (Moving.limit H:ℝ) ≤ (H:ℝ)^(0.003:ℝ))
    (g : H ≤ 16*s) : Moving.limit H ≤ s := by
  have t := scale_times e (x:=0.003) (y:=1) (by norm_num)
  rw [Real.rpow_one] at t
  have r : (H:ℝ) ≤ 16*s := by exact_mod_cast g
  exact Nat.cast_le (α:=ℝ) |>.mp (by linarith [Nat.cast_nonneg (α:=ℝ) (Moving.limit H)])

set_option maxHeartbeats 1600000 in
theorem prime_segment : SegmentLaw (fun _ => realPrime) := by
  intro k
  obtain ⟨d,r⟩ := band_event k
  refine ⟨d,?_⟩
  filter_upwards [r,extend_scale (Moving.cutoff_lt (by norm_num : 0 < (0.003:ℝ)))]
    with N y g a v u R h H e c f s t m n _
  have z := y v u R h e f m n (.one s t (cutoff_below e (g e).le m))
  have w : short s t (primeBand s t) = short s t realPrime := by
    ext n
    simp only [primeBand,short_apply]
    split <;> simp
  rwa [w] at z

set_option maxHeartbeats 1600000 in
theorem actual_prime : Law actualPrime := by
  refine prime_segment.law (fun _ _ _ => rfl) 0 ?_
  filter_upwards [log_event 1] with N l n _
  rw [prime_val,pow_zero,mul_one]
  split
  · simpa using l
  rw [abs_zero];exact Real.log_natCast_nonneg _

set_option maxHeartbeats 1600000 in
theorem actual_prime_distribution (hg : Center.PrimitiveGRH) :
    Narrow.Companion.Available Narrow.Companion.primesOnly := by
  exact prime_result hg actual_prime

end
end R124.Paper.Ray.Slab
end

-- R124Port.PanelMass
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
namespace Panel
open Model
open Pack (Shape primeBand OnBand)
variable {N H X Y Q p q m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε δ C : ℝ}
variable {I J : Finset ℕ} {R : Beam N a} {F G : AF} {u : Input} {o : Knot}
variable {α β γ : ℕ × ℕ} {A B : List Slot}

set_option maxHeartbeats 1600000 in
def raw (u : Input) (N : ℕ) : AF :=
  ⟨actualModel u N,by simp [actualModel,Model.rough]⟩

set_option maxHeartbeats 1600000 in
theorem raw_eq (u N n) : raw u N n = actualModel u N n := rfl

set_option maxHeartbeats 1600000 in
theorem divisor_cap (h : u ∈ models) (w : 1 < N) (n) :
    |divisorSum u N n| ≤ Rough.width u * tau n := by
  rw [Rough.expansion h w n,Rough.width,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  unfold Rough.slice
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans ?_)
  · intro d _
    simp only [Rough.atom,Bool.false_eq_true,ite_false]
    exact_mod_cast (abs_moebius_le_one (n:=d))
  rw [nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

set_option maxHeartbeats 1600000 in
theorem mixture_floor (e : u ∈ models) (p : o ∈ u.nodes) (r : rough N u.M o.q n) :
    (increment u o:ℝ) ≤ mixture u N n := by
  have l (k) (h : k ∈ u.nodes) : 0 ≤ Model.piece u N n k := by
    unfold Model.piece;split
    · exact Rat.cast_nonneg.mpr (inc_pos (Tree.Companion.valid e) h).le
    exact le_rfl
  have w (ks : List Knot) (v : ∀ k ∈ ks, k ∈ u.nodes) :
      0 ≤ (ks.map (Model.piece u N n)).sum := by
    refine List.sum_nonneg fun x h => ?_
    obtain ⟨k,y,rfl⟩ := List.mem_map.mp h
    exact l k (v k y)
  obtain ⟨a,b,z⟩ := List.append_of_mem p
  have y := w a (fun k t => by rw [z];simp [t])
  have g := w b (fun k t => by rw [z];simp [t])
  unfold mixture
  conv_rhs => arg 1; arg 2;rw [z]
  rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons,
    show Model.piece u N n o = (increment u o:ℝ) by simp [Model.piece,r]]
  linarith

set_option maxHeartbeats 1600000 in
theorem raw_cap (e : u ∈ models) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N}, 1 < N → ∀ n, 0 < n → |raw u N n| ≤ C*tau n^2 := by
  obtain ⟨o,h,w,_⟩ := Tree.Companion.first_ok e
  let m := (increment u o:ℝ)
  have p : 0 < m := Rat.cast_pos.mpr (inc_pos (Tree.Companion.valid e) h)
  refine ⟨max 1 ((1+Rough.width u)^2/m),le_max_left _ _,?_⟩
  intro N g n q
  rw [raw_eq,actualModel,abs_div]
  split
  · rename_i t
    rw [w] at t
    have a : m ≤ mixture u N n := mixture_floor e h t
    have b : |actualPrime N n| ≤ 1 := by unfold actualPrime;split <;> simp
    have j : |actualPrime N n-divisorSum u N n| ≤ (1+Rough.width u)*tau n :=
      (abs_sub _ _).trans (by rw [add_mul,one_mul]
                              exact add_le_add (b.trans (tau_ge q)) (divisor_cap e g n))
    rw [abs_pow,abs_of_pos (p.trans_le a)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    rw [div_mul_eq_mul_div,← mul_pow]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) j _) (p.trans_le a).le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) p a)
  rw [abs_zero,zero_div]
  have z : 0 ≤ max 1 ((1+Rough.width u)^2/m) := zero_le_one.trans (le_max_left _ _)
  positivity

set_option maxHeartbeats 1600000 in
theorem tau_prime (h : p.Prime) : tau p = 2 := by
  simp [tau,h.divisors,h.ne_one.symm]

set_option maxHeartbeats 1600000 in
theorem tau_mult (v : p.Coprime m) : tau (p*m) = tau p*tau m := by
  rw [tau,v.divisors_mul,card_map,Finset.card_attach,card_product,Nat.cast_mul]
  rfl

end Panel

end
end R124.Paper.Ray.Slab
end

-- R124Port.PanelGood
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
namespace Panel
open Model
open Pack (Shape primeBand OnBand)
variable {N H X Y Q p q m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε δ C : ℝ}
variable {I J : Finset ℕ} {R : Beam N a} {F G : AF} {u : Input} {o : Knot}
variable {α β γ : ℕ × ℕ} {A B : List Slot}

set_option maxHeartbeats 1600000 in
def wall (N : ℕ) (u : Input) (o : Knot) := ⌊(N:ℝ)^((o.q:ℝ)/u.M)⌋₊
set_option maxHeartbeats 1600000 in
def line (N : ℕ) (u : Input) (i : ℕ) := ⌈Rough.powN N (Rough.height u i)⌉₊-1

set_option maxHeartbeats 1600000 in
theorem line_cond (v : 1 < N) (h : 0 < m) :
    Rough.loc N m < Rough.height u i ↔ ¬ line N u i < m := by
  have a := Nat.zero_lt_of_lt v
  have z : 0 < ⌈Rough.powN N (Rough.height u i)⌉₊ := Nat.ceil_pos.mpr (by
    unfold Rough.powN;positivity)
  rw [Rough.loc_lt v h,←Nat.lt_ceil,line]
  omega

set_option maxHeartbeats 1600000 in
theorem wall_cond (v : u ∈ models) (h : p.Prime) (N : ℕ) (o : Knot) :
    rough N u.M o.q p ↔ wall N u o < p := by
  simp only [rough,h.ne_one,false_or,h.pos,true_and,h.minFac_eq,wall,Nat.floor_lt (by positivity :
    (0:ℝ) ≤ (N:ℝ)^((o.q:ℝ)/u.M)),Wedge.powered (Wedge.row_member v).1]

set_option maxHeartbeats 1600000 in
def borders (N s t : ℕ) (u : Input) :=
  insert s (insert t (((u.nodes.map (wall N u)).toFinset) ∪ (range u.H).image (line N u)))

set_option maxHeartbeats 1600000 in
def number (u : Input) := u.nodes.length + u.H + 2

set_option maxHeartbeats 1600000 in
theorem border_card (N s t u) : #(borders N s t u) ≤ number u := by
  unfold borders number
  refine (card_insert_le _ _).trans ?_
  apply Nat.add_le_add_right
  refine (card_insert_le _ _).trans ?_
  apply Nat.add_le_add_right
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (List.toFinset_card_le _).trans_eq (List.length_map _)
  exact card_image_le.trans_eq (card_range _)

set_option maxHeartbeats 1600000 in
theorem many_away (v : 1 < N) (l : 131072 ≤ Real.log N)
    (m : (#I:ℝ) ≤ Real.log N) (r : k+2 ≤ j) :
    Almost N k (fun n => ∀ s ∈ I, Away (delta N j) s n) := by
  let E (s : ℕ) := {n ∈ box (16*N) | ¬Away (delta N j) s n}
  have e (s) : (#(E s):ℝ) ≤ saving N (k+1) := by
    obtain ⟨B,_,u,z⟩ := away v l r s
    refine (Nat.cast_le.mpr (card_le_card (fun n (g : n ∈ E s) => ?_ :
      E s ⊆ B))).trans u
    by_contra b
    exact (mem_filter.mp g).2 (z n (mem_filter.mp g).1 b)
  refine ⟨I.biUnion E,?_,?_,?_⟩
  · intro n h
    obtain ⟨s,_,y⟩ := mem_biUnion.mp h
    exact (mem_filter.mp y).1
  · refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum (fun s _ => e s)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right m (save_nn _ _)).trans_eq
      (by simpa only [pow_one] using power_balance v 1 k)
  intro n g b s r
  by_contra y
  exact b (mem_biUnion.mpr ⟨s,r,mem_filter.mpr ⟨g,y⟩⟩)

set_option maxHeartbeats 1600000 in
structure Safe (u : Input) (N H s t : ℕ) (δ : ℝ) (n : ℕ) : Prop where
  clean : Clean (Moving.limit H) n
  cut : Steady δ s t n
  node : ∀ o ∈ u.nodes, Away δ (wall N u o) n
  step : ∀ i ∈ range u.H, Away δ (line N u i) n

set_option maxHeartbeats 1600000 in
theorem safe_event (k : ℕ) (u : Input) :
    ∀ᶠ N : ℕ in atTop, ∀ {H}, Scale N H → ∀ {j}, k+3 ≤ j →
      ∀ (s t), Almost N k (Safe u N H s t (delta N j)) := by
  filter_upwards [log_event 131072,log_event (number u),clean_event (k+1)]
    with N l a b H e j r s t
  have v := many_away e.big l ((Nat.cast_le.mpr (border_card N s t u)).trans a) r
  refine ((b e).both v e.big (by linarith)).weaken ?_
  intro n _ g
  exact ⟨g.1,⟨g.2 _ (mem_insert_self _ _),g.2 _ (mem_insert_of_mem (mem_insert_self _ _))⟩,
    fun o h => g.2 _ (mem_insert_of_mem (mem_insert_of_mem
      (mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨o,h,rfl⟩))))),
    fun i h => g.2 _ (mem_insert_of_mem (mem_insert_of_mem
      (mem_union_right _ (mem_image_of_mem _ h))))⟩

set_option maxHeartbeats 1600000 in
structure Near (δ : ℝ) (i j : ℕ) : Prop where
  left : (i:ℝ) ≤ (1+δ)*j
  right : (j:ℝ) ≤ (1+δ)*i

set_option maxHeartbeats 1600000 in
theorem Near.refl (h : 0 ≤ δ) (m : ℕ) : Near δ m m :=
  have t := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) m) (le_add_of_nonneg_right h)
  ⟨t,t⟩

set_option maxHeartbeats 1600000 in
theorem Near.mul (h : Tiny δ) (a : Near δ m n) (b : Near δ p q) :
    Near (8192*δ) (m*p) (n*q) := by
  have u : 0 ≤ δ := h.1
  have z : (1+δ)^2 ≤ 1+8192*δ := by nlinarith [h.2]
  have f {i j s t : ℕ} (x : (i:ℝ) ≤ (1+δ)*s) (y : (j:ℝ) ≤ (1+δ)*t) :
      (↑(i*j:ℕ):ℝ) ≤ (1+8192*δ)*↑(s*t:ℕ) := by
    rw [Nat.cast_mul,Nat.cast_mul]
    exact (mul_le_mul x y (by positivity) (by positivity)).trans
      (by linarith only [mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ (s:ℝ)*t)])
  exact ⟨f a.left b.left,f a.right b.right⟩

set_option maxHeartbeats 1600000 in
theorem Near.widen (h : Tiny δ) (a : Near δ m n) : Near (8192*δ) m n := by
  simpa using Near.mul h a (Near.refl h.1 1)

set_option maxHeartbeats 1600000 in
theorem Near.iff (v : Near (8192*δ) i j) (a : Away δ s i) (b : Away δ s j) :
    s < i ↔ s < j := by
  rcases le_total i j with u|u
  · exact b.stable u v.right
  exact (a.stable u v.left).symm

set_option maxHeartbeats 1600000 in
theorem Near.same (v : Near (8192*δ) i j) (a : Steady δ s t i) (b : Steady δ s t j) :
    i ∈ Ioc s t ↔ j ∈ Ioc s t := by
  rw [mem_Ioc,mem_Ioc,v.iff a.1 b.1,←not_lt,←not_lt (a:=t),v.iff a.2 b.2]

set_option maxHeartbeats 1600000 in
theorem row_near (l : 1 < N) (h : i ∈ row s t (mesh N j) α)
    (g : m ∈ row s t (mesh N j) α) : Near (delta N j) i m := by
  have r : α ∈ tiles s t (mesh N j) := mem_image.mpr ⟨i,mem_filter.mp h⟩
  have z := first_pos r
  rw [row_eq r,mem_Ioc] at h g
  have y := cell_range r l
  have p : 0 ≤ 1+delta N j := add_nonneg zero_le_one (inv_nonneg.mpr (pow_nonneg (pos l).le j))
  exact ⟨(Nat.cast_le.mpr h.2).trans (y.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (by omega)) p)),(Nat.cast_le.mpr g.2).trans (y.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (by omega)) p))⟩

end Panel

end
end R124.Paper.Ray.Slab
end

-- R124Port.PanelScores
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
namespace Panel
open Model
open Pack (Shape primeBand OnBand)
variable {N H X Y Q p q m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε δ C : ℝ}
variable {I J : Finset ℕ} {R : Beam N a} {F G : AF} {u : Input} {o : Knot}
variable {α β γ : ℕ × ℕ} {A B : List Slot}

set_option maxHeartbeats 1600000 in
def bit (N : ℕ) (u : Input) (i d : ℕ) : ℝ :=
  if Rough.loc N d < Rough.height u i then 1 else 0

set_option maxHeartbeats 1600000 in
theorem div_split (v : p.Coprime m) (x : p.Prime) (f : ℕ → ℝ) :
    ∑ d ∈ (p*m).divisors, f d = ∑ d ∈ m.divisors, (f d + f (p*d)) := by
  rw [v.divisors_mul,sum_map]
  have y := sum_attach (p.divisors ×ˢ m.divisors) (fun r => f (r.1*r.2))
  refine y.trans ?_
  rw [sum_product,x.divisors,sum_insert (by simp [x.ne_one.symm]),sum_singleton,
    ←sum_add_distrib]
  simp

set_option maxHeartbeats 1600000 in
theorem slice_prime (u : Input) (N i : ℕ) (v : p.Coprime m) (x : p.Prime) :
    Rough.slice N (Rough.height u i) (p*m) =
      ∑ d ∈ m.divisors, ((moebius d:ℤ):ℝ) * (bit N u i d - bit N u i (p*d)) := by
  rw [Rough.slice,sum_filter,div_split v x]
  refine sum_congr rfl fun d t => ?_
  have h := Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp t).1 v
  simp only [Rough.atom,Bool.false_eq_true,ite_false,
    isMultiplicative_moebius.map_mul_of_coprime h,moebius_apply_prime x,bit]
  split_ifs <;> push_cast <;> ring

set_option maxHeartbeats 1600000 in
theorem slice_two (u : Input) (N i : ℕ) (v : p.Coprime m) (x : p.Prime) (y : m.Prime) :
    Rough.slice N (Rough.height u i) (p*m) =
      bit N u i 1 - bit N u i p - bit N u i m + bit N u i (p*m) := by
  rw [slice_prime u N i v x,y.divisors,sum_insert (by simp [y.ne_one.symm]),sum_singleton]
  simp only [moebius_apply_prime y,mul_one,moebius_apply_one,Int.cast_neg,Int.cast_one]
  ring

set_option maxHeartbeats 1600000 in
theorem Safe.bit_eq {a b : ℕ} (e : 1 < N) (g : Safe u N H s t δ n)
    (v : Safe u N H s t δ m) (h : i ∈ range u.H)
    (z : Near (8192*δ) a b) (f : a ∣ n) (w : b ∣ m) (r : 0 < a) (y : 0 < b) :
    bit N u i a = bit N u i b := by
  have j := z.iff ((g.step _ h).dvd f) ((v.step _ h).dvd w)
  simp only [bit,line_cond e r,line_cond e y,j]

set_option maxHeartbeats 1600000 in
theorem compare_rough (v : u ∈ models) {a b : ℕ} (g : Safe u N H s t δ n)
    (y : Safe u N H s t δ m) (h : o ∈ u.nodes)
    (z : Near (8192*δ) a b) (f : a ∣ n) (w : b ∣ m) (r : a.Prime) (d : b.Prime) :
    rough N u.M o.q a ↔ rough N u.M o.q b := by
  rw [wall_cond v r,wall_cond v d]
  exact z.iff ((g.node _ h).dvd f) ((y.node _ h).dvd w)

set_option maxHeartbeats 1600000 in
theorem raw_congr (v : u ∈ models) (l : 1 < N) (c : n.Prime ↔ m.Prime)
    (r : ∀ o ∈ u.nodes, rough N u.M o.q n ↔ rough N u.M o.q m)
    (w : ∀ i ∈ range u.H, Rough.slice N (Rough.height u i) n =
      Rough.slice N (Rough.height u i) m) : raw u N n = raw u N m := by
  have x : divisorSum u N n = divisorSum u N m := by
    rw [Rough.expansion v l n,Rough.expansion v l m]
    exact sum_congr rfl fun i h => by rw [w i h]
  have t : mixture u N n = mixture u N m := by
    unfold mixture
    congr 1
    exact List.map_congr_left (fun o h => by simp only [Model.piece,r o h])
  obtain ⟨o,h,y,_⟩ := Tree.Companion.first_ok v
  simp only [raw_eq,actualModel,actualPrime,x,t,y,r o h,c]

set_option maxHeartbeats 1600000 in
theorem raw_replace (v : u ∈ models) (e : 1 < N) (l : Tiny δ)
    (w : 0 < m) (a : p.Prime) (b : q.Prime) (c : p.Coprime m) (d : q.Coprime m)
    (h : Near δ p q) (g : Safe u N H s t δ (p*m)) (y : Safe u N H s t δ (q*m)) :
    raw u N (p*m) = raw u N (q*m) := by
  refine raw_congr v e ?_ ?_ ?_
  · simp [Nat.prime_mul_iff,a,b,a.ne_one,b.ne_one]
  · intro o t
    rw [Wedge.both a.pos w,Wedge.both b.pos w]
    exact and_congr_left' (compare_rough v g y t (h.widen l)
      (dvd_mul_right _ _) (dvd_mul_right _ _) a b)
  intro i z
  rw [slice_prime u N i c a,slice_prime u N i d b]
  refine sum_congr rfl fun k j => ?_
  have r := Nat.pos_of_mem_divisors j
  have x := (Nat.mem_divisors.mp j).1
  rw [g.bit_eq e y z (h.mul l (Near.refl l.1 k)) (mul_dvd_mul_left _ x)
    (mul_dvd_mul_left _ x) (Nat.mul_pos a.pos r) (Nat.mul_pos b.pos r)]

set_option maxHeartbeats 1600000 in
theorem raw_two {p' q' : ℕ} (v : u ∈ models) (e : 1 < N) (l : Tiny δ)
    (a : p.Prime) (b : q.Prime) (a' : p'.Prime) (b' : q'.Prime)
    (c : p.Coprime q) (d : p'.Coprime q') (h : Near δ p p') (r : Near δ q q')
    (g : Safe u N H s t δ (p*q)) (y : Safe u N H s t δ (p'*q')) :
    raw u N (p*q) = raw u N (p'*q') := by
  refine raw_congr v e ?_ ?_ ?_
  · simp [Nat.not_prime_mul a.ne_one b.ne_one,Nat.not_prime_mul a'.ne_one b'.ne_one]
  · intro o t
    rw [Wedge.both a.pos b.pos,Wedge.both a'.pos b'.pos]
    exact and_congr (compare_rough v g y t (h.widen l) (dvd_mul_right _ _) (dvd_mul_right _ _) a a')
      (compare_rough v g y t (r.widen l) (dvd_mul_left _ _) (dvd_mul_left _ _) b b')
  intro i z
  rw [slice_two u N i c a b,slice_two u N i d a' b',
    g.bit_eq e y z (h.widen l) (dvd_mul_right _ _) (dvd_mul_right _ _) a.pos a'.pos,
    g.bit_eq e y z (r.widen l) (dvd_mul_left _ _) (dvd_mul_left _ _) b.pos b'.pos,
    g.bit_eq e y z (h.mul l r) (dvd_refl _) (dvd_refl _) (Nat.mul_pos a.pos b.pos)
      (Nat.mul_pos a'.pos b'.pos)]

set_option maxHeartbeats 1600000 in
theorem raw_one (v : u ∈ models) (e : 1 < N) (l : Tiny δ)
    (a : p.Prime) (b : q.Prime) (h : Near δ p q)
    (g : Safe u N H s t δ p) (y : Safe u N H s t δ q) : raw u N p = raw u N q := by
  simpa using raw_replace v e l Nat.one_pos a b (by simp) (by simp) h
    (by simpa using g : Safe u N H s t δ (p*1)) (by simpa using y : Safe u N H s t δ (q*1))

end Panel

end
end R124.Paper.Ray.Slab
end

-- R124Port.PanelFrame
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
namespace Panel
open Model
open Pack (Shape primeBand OnBand)
variable {N H X Y Q p q m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε δ C : ℝ}
variable {I J : Finset ℕ} {R : Beam N a} {F G : AF} {u : Input} {o : Knot}
variable {α β γ : ℕ × ℕ} {A B : List Slot}

set_option maxHeartbeats 1600000 in
def base (H : ℕ) := ⌊(H:ℝ)^(0.02:ℝ)⌋₊

set_option maxHeartbeats 1600000 in
structure Frame (u : Input) (N H s t j : ℕ) : Prop where
  valid : u ∈ models
  scale : Scale N H
  lower : H ≤ 16*s
  upper : 2*t ≤ H
  tm : t ≤ N
  big : 131072 ≤ Real.log N
  tiny : Tiny (delta N j)
  gap : (Moving.limit H:ℝ) ≤ (H:ℝ)^(0.003:ℝ)
  z : 4 ≤ Moving.limit H
  cap : ∀ n, 0 < n → |raw u N n| ≤ (Real.log N/16)*tau n^2

set_option maxHeartbeats 1600000 in
theorem frame_event (g : u ∈ models) :
    ∀ᶠ N : ℕ in atTop, ∀ {H}, Scale N H → ∀ {s t j}, H ≤ 16*s → 2*t ≤ H → t ≤ N →
        1 ≤ j → Frame u N H s t j := by
  obtain ⟨C,_,r⟩ := raw_cap g
  filter_upwards [log_event 131072,log_event (16*C),cutoff_event 1,
    extend_scale (Moving.cutoff_lt (by norm_num : 0 < (0.003:ℝ)))]
    with N v w y z H e s t j p q l k
  have a := y e
  rw [pow_one] at a
  refine ⟨g,e,p,q,l,v,delta_tiny (by linarith) k,(z e).le,?_,fun n h =>
    (r e.big n h).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩
  exact_mod_cast (by linarith : (4:ℝ) ≤ Moving.limit H)

set_option maxHeartbeats 1600000 in
theorem base_low (e : Scale N H) : (H:ℝ)^(0.003:ℝ) ≤ base H := by
  have a := scale_times e (x:=0.003) (y:=0.02) (by norm_num)
  have y : (H:ℝ)^(0.02:ℝ) < (base H:ℝ)+1 := Nat.lt_floor_add_one _
  have b := scale_const e (x:=0.003) (by norm_num)
  linarith

set_option maxHeartbeats 1600000 in
theorem base_span (e : Scale N H) : base H ≤ Pack.span H := by
  unfold base Pack.span
  exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (scale_big e).le (by norm_num))

namespace Frame
variable (e : Frame u N H s t j)

include e

set_option maxHeartbeats 1600000 in
theorem lp : 1 ≤ Real.log N := le_trans (by norm_num) e.big

set_option maxHeartbeats 1600000 in
theorem zlow : Moving.limit H ≤ base H :=
  Nat.cast_le (α:=ℝ) |>.mp (e.gap.trans (base_low e.scale))

set_option maxHeartbeats 1600000 in
theorem zspan : Moving.limit H ≤ Pack.span H := e.zlow.trans (base_span e.scale)

set_option maxHeartbeats 1600000 in
theorem raw_rough (r : raw u N n ≠ 0) (b : p.Prime) (g : p ∣ n) : base H < p := by
  have y : rough N u.M (firstQ u) n := by
    by_contra z
    simp [raw_eq,actualModel,z] at r
  obtain ⟨o,m,w,_⟩ := Tree.Companion.first_ok e.valid
  rw [w] at y
  have z := (Wedge.powered (Wedge.row_member e.valid).1).mp
    ((Wedge.all_factors (positive r)).mp y p b g)
  have v := (Tree.Companion.cap_ok e.valid m).1
  have h := e.scale
  rw [base,Nat.floor_lt (by positivity)]
  apply lt_of_le_of_lt _ z
  rw [Real.rpow_def_of_pos (scale_pos h),
    Real.rpow_def_of_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt h.big)),Real.exp_le_exp]
  unfold Marks.η Tree.Companion.fraction at v
  linarith only [mul_le_mul_of_nonneg_left v (pos h.big).le,h.lo,scale_log h]

set_option maxHeartbeats 1600000 in
theorem raw_odd (r : raw u N n ≠ 0) : Odd n := by
  rw [←Nat.coprime_two_left,Nat.prime_two.coprime_iff_not_dvd]
  intro d
  have g := e.raw_rough r Nat.prime_two d
  have := e.z.trans e.zlow
  omega

set_option maxHeartbeats 1600000 in
theorem large_n (g : n ∈ Ioc s t) : 1 < n := by
  have h : (1024:ℝ) ≤ (H:ℝ) := by simpa only [Real.rpow_one] using scale_const e.scale (x:=1) (by norm_num)
  have v : 1024 ≤ H := by exact_mod_cast h
  have := e.lower
  have := (mem_Ioc.mp g).1
  omega

set_option maxHeartbeats 1600000 in
theorem span_top : Pack.span H ≤ 16*N := Pack.span_small e.scale

end Frame

end Panel

end
end R124.Paper.Ray.Slab
end

-- R124Port.PanelPick
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
namespace Panel
open Model
open Pack (Shape primeBand OnBand)
variable {N H X Y Q p q m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε δ C : ℝ}
variable {I J : Finset ℕ} {R : Beam N a} {F G : AF} {u : Input} {o : Knot}
variable {α β γ : ℕ × ℕ} {A B : List Slot}

set_option maxHeartbeats 1600000 in
def pick {ι : Type} (P : ι → Prop) (f : ι → ℝ) : ℝ :=
  if h : ∃ i, P i then f h.choose else 0

section
variable {ι : Type} {P : ι → Prop} {f : ι → ℝ}

set_option maxHeartbeats 1600000 in
theorem pick_ne (y : pick P f ≠ 0) : ∃ i, P i ∧ pick P f = f i := by
  by_cases h : ∃ i, P i
  · exact ⟨h.choose,h.choose_spec,dite_eq_left h⟩
  exact (y (dite_eq_right h)).elim

set_option maxHeartbeats 1600000 in
theorem pick_eq {i : ι} (v : P i) (h : ∀ m, P m → f m = f i) : pick P f = f i := by
  have w : ∃ i, P i := ⟨_,v⟩
  rw [pick,dite_eq_left w]
  exact h _ w.choose_spec

set_option maxHeartbeats 1600000 in
theorem pick_bound (p : 0 ≤ C) (b : ∀ i, P i → |f i| ≤ C) : |pick P f| ≤ C := by
  by_cases t : pick P f = 0
  · rwa [t,abs_zero]
  obtain ⟨i,h,y⟩ := pick_ne t
  rw [y];exact b _ h

end

set_option maxHeartbeats 1600000 in
def bandPrime (s t k : ℕ) (α : ℕ × ℕ) := primeBand (first s t k α-1) (last s t k α)
set_option maxHeartbeats 1600000 in
def index (s t n : ℕ) : Prop := n ∈ Ioc s t ∧ n.Prime

set_option maxHeartbeats 1600000 in
theorem band_apply (h : α ∈ tiles s t k) (n) :
    bandPrime s t k α n = if index s t n ∧ keyCell k n=α then 1 else 0 := by
  rw [bandPrime,primeBand,short_apply,←row_eq h,prime_val]
  simp only [index,row,mem_filter]
  by_cases a : n ∈ Ioc s t <;> by_cases b : n.Prime <;> simp [a,b]

set_option maxHeartbeats 1600000 in
theorem band_sum (s t k n : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ i ∈ tiles s t k, f i * bandPrime s t k i n) =
      if index s t n then f (keyCell k n) else 0 := by
  by_cases v : index s t n
  · have x : keyCell k n ∈ tiles s t k := mem_image_of_mem _ v.1
    rw [ite_eq_left v,sum_eq_single_of_mem _ x]
    · rw [band_apply x,ite_eq_left ⟨v,rfl⟩,mul_one]
    exact fun i h t => by rw [band_apply h,ite_eq_right (fun g => t g.2.symm),mul_zero]
  rw [ite_eq_right v]
  exact sum_eq_zero fun i h => by rw [band_apply h,ite_eq_right (fun g => v g.1),mul_zero]

set_option maxHeartbeats 1600000 in
theorem bucket (z : p ∈ Ioc s t) (k : ℕ) : p ∈ row s t k (keyCell k p) :=
  mem_filter.mpr ⟨z,rfl⟩

set_option maxHeartbeats 1600000 in
theorem band_band (s t k m n : ℕ) (f : ℕ × ℕ → ℕ × ℕ → ℝ) :
    (∑ i ∈ tiles s t k, ∑ j ∈ tiles s t k, f i j *
      (bandPrime s t k i m * bandPrime s t k j n)) =
      if index s t m ∧ index s t n then f (keyCell k m) (keyCell k n) else 0 := by
  have g (i) :
      (∑ j ∈ tiles s t k, f i j * (bandPrime s t k i m * bandPrime s t k j n)) =
        (if index s t n then f i (keyCell k n) else 0) * bandPrime s t k i m := by
    rw [←band_sum s t k n (f i),sum_mul]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [g]
  by_cases y : index s t n
  · simp only [y,and_true,ite_true]
    exact band_sum s t k m (fun i => f i (keyCell k n))
  simp [y]

set_option maxHeartbeats 1600000 in
theorem Clean.coprime (e : Clean Z (p*m)) (a : p.Prime) (v : Z < p) : p.Coprime m := by
  rw [a.coprime_iff_not_dvd]
  intro r
  exact e p v (by rw [sq];exact mul_dvd_mul_left _ r)

end Panel

end
end R124.Paper.Ray.Slab
end

-- R124Port.PanelTall
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
namespace Panel
open Model
open Pack (Shape primeBand OnBand)
variable {N H X Y Q p q m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε δ C : ℝ}
variable {I J : Finset ℕ} {R : Beam N a} {F G : AF} {u : Input} {o : Knot}
variable {α β γ : ℕ × ℕ} {A B : List Slot}

set_option maxHeartbeats 1600000 in
def upperRows (N H j : ℕ) := tiles (Pack.span H) (16*N) (mesh N j)
set_option maxHeartbeats 1600000 in
def ub (N H j : ℕ) := bandPrime (Pack.span H) (16*N) (mesh N j)
set_option maxHeartbeats 1600000 in
def bigP (H p : ℕ) := p.Prime ∧ Pack.span H < p
set_option maxHeartbeats 1600000 in
def high (N H p : ℕ) := index (Pack.span H) (16*N) p

set_option maxHeartbeats 1600000 in
def tally (u : Input) (N H s t j : ℕ) (α : ℕ × ℕ) :=
  pick (fun p => p ∈ row (Pack.span H) (16*N) (mesh N j) α ∧
    p.Prime ∧ Safe u N H s t (delta N j) p) (raw u N)

set_option maxHeartbeats 1600000 in
def pairTally (u : Input) (N H s t j : ℕ) (α β : ℕ × ℕ) :=
  pick (fun x : ℕ × ℕ => x.1 ∈ row (Pack.span H) (16*N) (mesh N j) α ∧
    x.2 ∈ row (Pack.span H) (16*N) (mesh N j) β ∧ x.1.Prime ∧ x.2.Prime ∧
    Safe u N H s t (delta N j) (x.1*x.2)) (fun x => raw u N (x.1*x.2)/2)

set_option maxHeartbeats 1600000 in
def single (u : Input) (N H s t j : ℕ) : AF :=
  ∑ α ∈ upperRows N H j, tally u N H s t j α • short s t (ub N H j α)

set_option maxHeartbeats 1600000 in
def double (u : Input) (N H s t j : ℕ) : AF :=
  ∑ α ∈ upperRows N H j, ∑ β ∈ upperRows N H j,
    pairTally u N H s t j α β • short s t (ub N H j α * ub N H j β)

set_option maxHeartbeats 1600000 in
def pairs (N H n : ℕ) :=
  {d ∈ n.divisors | high N H d ∧ high N H (n/d)}

set_option maxHeartbeats 1600000 in
theorem single_at (u : Input) (N H s t j n) : single u N H s t j n =
    if n ∈ Ioc s t then
      (if high N H n then tally u N H s t j (keyCell (mesh N j) n) else 0) else 0 := by
  rw [single,sum_apply]
  simp only [scale_apply,short_apply]
  by_cases r : n ∈ Ioc s t
  · simp only [ite_eq_left r]
    exact band_sum _ _ _ _ _
  simp [r]

set_option maxHeartbeats 1600000 in
theorem double_at (u : Input) (N H s t j n) : double u N H s t j n =
    if n ∈ Ioc s t then
      ∑ d ∈ pairs N H n, pairTally u N H s t j (keyCell (mesh N j) d)
        (keyCell (mesh N j) (n/d)) else 0 := by
  simp only [double,sum_apply,scale_apply,short_apply]
  by_cases v : n ∈ Ioc s t
  · simp only [ite_eq_left v,conv,mul_sum]
    conv_lhs =>
      arg 2;ext i
      rw [sum_comm]
    rw [sum_comm,pairs,sum_filter]
    exact sum_congr rfl fun d _ => band_band _ _ _ _ _ _
  simp [v]

namespace Frame
variable (e : Frame u N H s t j)
include e

set_option maxHeartbeats 1600000 in
theorem tall_fee (α) : |tally u N H s t j α| ≤ Real.log N := by
  refine pick_bound (pos e.scale.big).le (fun p g => (e.cap p g.2.1.pos).trans ?_)
  rw [tau_prime g.2.1]
  linarith only [e.lp]

set_option maxHeartbeats 1600000 in
theorem tall_pair {p q : ℕ}
    (h : p ∈ row (Pack.span H) (16*N) (mesh N j) α)
    (x : p.Prime) (w : Safe u N H s t (delta N j) (p*q)) : p.Coprime q :=
  Clean.coprime w.clean x (e.zspan.trans_lt (mem_Ioc.mp (mem_filter.mp h).1).1)

set_option maxHeartbeats 1600000 in
theorem pair_fee (α β) : |pairTally u N H s t j α β| ≤ Real.log N := by
  refine pick_bound (pos e.scale.big).le ?_
  rintro ⟨p,q⟩ ⟨a,_,x,y,g⟩
  have b := e.cap (p*q) (Nat.mul_pos x.pos y.pos)
  rw [tau_mult (e.tall_pair a x g),tau_prime x,tau_prime y] at b
  change |raw u N (p*q)/2| ≤ _
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [b,e.lp]

set_option maxHeartbeats 1600000 in
theorem tally_eq (x : high N H n) (g : Safe u N H s t (delta N j) n) :
    tally u N H s t j (keyCell (mesh N j) n) = raw u N n := by
  refine pick_eq (i:=n) ⟨bucket x.1 _,x.2,g⟩ ?_
  rintro p ⟨z,r,y⟩
  exact raw_one e.valid e.scale.big e.tiny r x.2 (row_near e.scale.big z (bucket x.1 _)) y g

set_option maxHeartbeats 1600000 in
theorem pair_eq (x : high N H p) (y : high N H q)
    (g : Safe u N H s t (delta N j) (p*q)) :
    pairTally u N H s t j (keyCell (mesh N j) p) (keyCell (mesh N j) q) = raw u N (p*q)/2 := by
  refine pick_eq (i:=(p,q)) ⟨bucket x.1 _,bucket y.1 _,x.2,y.2,g⟩ ?_
  rintro ⟨m,n⟩ ⟨a,b,r,z,y'⟩
  have v := raw_two e.valid e.scale.big e.tiny r z x.2 y.2
    (e.tall_pair a r y') (e.tall_pair (bucket x.1 _) x.2 g)
    (row_near e.scale.big a (bucket x.1 _)) (row_near e.scale.big b (bucket y.1 _)) y' g
  exact congrArg (fun t => t/2) v
end Frame

end Panel

end
end R124.Paper.Ray.Slab
end

-- R124Port.PanelTop
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
namespace Panel
open Model
open Pack (Shape primeBand OnBand)
variable {N H X Y Q p q m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε δ C : ℝ}
variable {I J : Finset ℕ} {R : Beam N a} {F G : AF} {u : Input} {o : Knot}
variable {α β γ : ℕ × ℕ} {A B : List Slot}

set_option maxHeartbeats 1600000 in
def Top (H n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → Pack.span H < p

set_option maxHeartbeats 1600000 in
theorem high_top (h : high N H n) : Top H n := by
  intro p g v
  rw [(Nat.prime_dvd_prime_iff_eq g h.2).mp v]
  exact (mem_Ioc.mp h.1).1

set_option maxHeartbeats 1600000 in
theorem pair_top (h : p ∈ pairs N H n) : Top H n ∧ ¬n.Prime := by
  obtain ⟨d,a,b⟩ := mem_filter.mp h
  have w := Nat.mul_div_cancel' (Nat.mem_divisors.mp d).1
  refine ⟨?_,fun g => (Nat.not_prime_mul a.2.ne_one b.2.ne_one) (w.symm ▸ g)⟩
  intro q u t
  rw [←w] at t
  exact (u.dvd_mul.mp t).elim (high_top a q u) (high_top b q u)

set_option maxHeartbeats 1600000 in
theorem pair_exact (a : high N H p) (b : high N H q) : pairs N H (p*q) = {p,q} := by
  have x := a.2
  have y := b.2
  have r := (Nat.mul_pos x.pos y.pos).ne'
  ext m
  rw [pairs,mem_filter,Nat.mem_divisors,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨d,_⟩,t,_⟩
    exact (t.2.dvd_mul.mp d).imp (Nat.prime_dvd_prime_iff_eq t.2 x).mp
      (Nat.prime_dvd_prime_iff_eq t.2 y).mp
  rintro (rfl|rfl)
  · rw [Nat.mul_div_cancel_left q x.pos]
    exact ⟨⟨dvd_mul_right _ _,r⟩,a,b⟩
  rw [Nat.mul_div_left p y.pos]
  exact ⟨⟨dvd_mul_left _ _,r⟩,b,a⟩

set_option maxHeartbeats 1600000 in
theorem two_factors (e : Scale N H) (z : n ≤ H) (g : 1 < n) (a : Top H n)
    (r : ¬n.Prime) : ∃ p q, n=p*q ∧ high N H p ∧ high N H q := by
  obtain ⟨p,u,d⟩ := Nat.exists_prime_and_dvd g.ne'
  obtain ⟨q,y⟩ := d
  subst n
  have n₀ := Nat.zero_lt_of_lt g
  have v := Nat.pos_of_mul_pos_left n₀
  have k : Pack.span H < p := a _ u (dvd_mul_right _ _)
  have f : q ≠ 1 := by intro t; simp [t,u] at r
  have t : q.Prime := by
    by_contra w
    obtain ⟨b,l,i⟩ := Nat.exists_prime_and_dvd f
    obtain ⟨c,j⟩ := i
    subst q
    have b₀ : Pack.span H < b := a b l (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    have c₀ : Pack.span H < c := by
      have r₁ : c ≠ 1 := by intro o; simp [o,l] at w
      obtain ⟨m,x,d⟩ := Nat.exists_prime_and_dvd r₁
      have g₁ := a m x (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right d _) _)
      exact g₁.trans_le (Nat.le_of_dvd (Nat.pos_of_mul_pos_left v) d)
    have t₁ : Pack.span H^3 < p*(b*c) := by
      rw [pow_succ',sq]
      exact Nat.mul_lt_mul_of_lt_of_lt k (Nat.mul_lt_mul_of_lt_of_lt b₀ c₀)
    exact (Pack.span_power e).not_ge (t₁.le.trans z)
  have q₀ := a _ t (dvd_mul_left _ _)
  have x := z.trans e.small
  exact ⟨p,q,rfl,⟨mem_Ioc.mpr ⟨k,(Nat.le_mul_of_pos_right _ t.pos).trans x⟩,u⟩,
    ⟨mem_Ioc.mpr ⟨q₀,(Nat.le_mul_of_pos_left _ u.pos).trans x⟩,t⟩⟩

namespace Frame
variable (e : Frame u N H s t j)
include e

set_option maxHeartbeats 1600000 in
theorem pair_card (p : n ∈ Ioc s t) (l : Safe u N H s t (delta N j) n)
    (w : Top H n) (h : ¬n.Prime) : #(pairs N H n) = 2 := by
  have v := (mem_Ioc.mp p).2.trans (show t ≤ H by have := e.upper;omega)
  obtain ⟨p,q,rfl,a,b⟩ := two_factors e.scale v (e.large_n p) w h
  have d := Clean.coprime l.clean a.2 (e.zspan.trans_lt (mem_Ioc.mp a.1).1)
  rw [pair_exact a b,card_pair ((Nat.coprime_primes a.2 b.2).mp d)]

set_option maxHeartbeats 1600000 in
theorem safe_pair (r : n ∈ Ioc s t) (g : Safe u N H s t (delta N j) n) :
    double u N H s t j n = (#(pairs N H n):ℝ) * (raw u N n/2) := by
  rw [double_at,ite_eq_left r,←nsmul_eq_mul,←sum_const]
  refine sum_congr rfl fun p h => ?_
  obtain ⟨d,x,y⟩ := mem_filter.mp h
  have w := Nat.mul_div_cancel' (Nat.mem_divisors.mp d).1
  rw [e.pair_eq x y (by rw [w];exact g),w]

set_option maxHeartbeats 1600000 in
theorem safe_high (g : Safe u N H s t (delta N j) n) :
    (single u N H s t j + double u N H s t j) n =
      if Top H n then short s t (raw u N) n else 0 := by
  rw [add_apply,single_at,short_apply]
  by_cases v : n ∈ Ioc s t
  case neg => simp [v,double_at]
  rw [e.safe_pair v g,ite_eq_left v,ite_eq_left v]
  by_cases a : Top H n
  · rw [ite_eq_left a]
    by_cases p : n.Prime
    · have y : n ≤ 16*N := by have := e.tm; have := (mem_Ioc.mp v).2; omega
      have b : high N H n := ⟨mem_Ioc.mpr ⟨a _ p (dvd_refl _),y⟩,p⟩
      have t : pairs N H n = ∅ := eq_empty_of_forall_notMem fun i h => (pair_top h).2 p
      simp [b,t,e.tally_eq b g]
    rw [ite_eq_right (fun h => p h.2),e.pair_card v g a p]
    push_cast;ring
  have z : pairs N H n = ∅ := eq_empty_of_forall_notMem fun i h => a (pair_top h).1
  rw [ite_eq_right (fun h => a (high_top h)),ite_eq_right a,z]
  simp
end Frame

end Panel

end
end R124.Paper.Ray.Slab
end

-- R124Port.PanelPaid
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
namespace Panel
open Model
open Pack (Shape primeBand OnBand)
variable {N H X Y Q p q m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε δ C : ℝ}
variable {I J : Finset ℕ} {R : Beam N a} {F G : AF} {u : Input} {o : Knot}
variable {α β γ : ℕ × ℕ} {A B : List Slot}

set_option maxHeartbeats 1600000 in
def unitsCost (j : ℕ) := (j+2)+((j+2)+1)

set_option maxHeartbeats 1600000 in
theorem pay_total {ι : Type} (I : Finset ι) (A : ι → AF) (R : Beam N a) (c : ℕ)
    (q : 0 ≤ x) (h : (#I:ℝ) ≤ y) (v : ∀ i ∈ I, ‖pay R c (A i)‖ ≤ x) :
    ‖pay R c (∑ i ∈ I, A i)‖ ≤ y*x := by
  rw [pay_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum v).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h q

set_option maxHeartbeats 1600000 in
theorem pay_all {ι : Type} (I : Finset ι) (A : ι → AF) (R : Beam N a) (c : ℕ)
    (p : 1 < N) (h : (#I:ℝ) ≤ Real.log N^d)
    (v : ∀ i ∈ I, ‖pay R c (A i)‖ ≤ saving N (k+d)) :
    ‖pay R c (∑ i ∈ I, A i)‖ ≤ saving N k :=
  (pay_total I A R c (save_nn _ _) h v).trans_eq (power_balance p d k)

set_option maxHeartbeats 1600000 in
theorem pay_factor (p : 1 < N) (v : |x| ≤ Real.log N)
    (h : ‖pay R c F‖ ≤ saving N (k+1)) : ‖pay R c (x • F)‖ ≤ saving N k := by
  rw [pay_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul v h (norm_nonneg _) (pos p).le).trans_eq (by
    simpa only [pow_one] using power_balance p 1 k)

namespace Frame
variable (e : Frame u N H s t j)
include e

set_option maxHeartbeats 1600000 in
theorem count : (#(upperRows N H j):ℝ) ≤ Real.log N^(j+2) :=
  mesh_cost e.scale.big (by linarith [e.big]) le_rfl _ _

set_option maxHeartbeats 1600000 in
theorem ub_low (y : α ∈ upperRows N H j) :
    Moving.limit H ≤ first (Pack.span H) (16*N) (mesh N j) α - 1 := by
  have x := (mem_Ioc.mp (mem_filter.mp (first_mem y)).1).1
  exact e.zspan.trans (by omega)

set_option maxHeartbeats 1600000 in
theorem single_pay (g : OnBand R H c (k+unitsCost j)) :
    ‖pay R c (single u N H s t j)‖ ≤ saving N k := by
  refine pay_all _ _ _ _ e.scale.big e.count ?_
  intro α y
  refine pay_factor e.scale.big (e.tall_fee α) ?_
  refine (g e.lower e.upper (F:=ub N H j α) (.one _ _ (e.ub_low y))).trans ?_
  exact save_mono e.lp (by unfold unitsCost;omega)

set_option maxHeartbeats 1600000 in
theorem double_pay (g : OnBand R H c (k+unitsCost j)) :
    ‖pay R c (double u N H s t j)‖ ≤ saving N k := by
  refine pay_all _ _ _ _ e.scale.big e.count ?_
  intro α y
  refine pay_all _ _ _ _ e.scale.big e.count ?_
  intro β z
  refine pay_factor e.scale.big (e.pair_fee α β) ?_
  refine (g e.lower e.upper (F:=ub N H j α * ub N H j β)
    (.two _ _ _ _ (e.ub_low y) (e.ub_low z))).trans ?_
  exact save_mono e.lp (by unfold unitsCost;omega)

set_option maxHeartbeats 1600000 in
theorem single_bound (n : ℕ) : |single u N H s t j n| ≤ Real.log N := by
  rw [single_at]
  split_ifs
  · exact e.tall_fee _
  all_goals rw [abs_zero];exact Real.log_natCast_nonneg _

set_option maxHeartbeats 1600000 in
theorem double_bound (n : ℕ) : |double u N H s t j n| ≤ Real.log N*tau n := by
  rw [double_at]
  split
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (Real.log N) (fun _ _ => e.pair_fee _ _)).trans ?_
    rw [nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
      (pos e.scale.big).le
  rw [abs_zero];exact mul_nonneg (pos e.scale.big).le (tau_nn _)

end Frame

end Panel

end
end R124.Paper.Ray.Slab
end

-- R124Port.PanelMiddle
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
namespace Panel
open Model
open Pack (Shape primeBand OnBand)
variable {N H X Y Q p q m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε δ C : ℝ}
variable {I J : Finset ℕ} {R : Beam N a} {F G : AF} {u : Input} {o : Knot}
variable {α β γ : ℕ × ℕ} {A B : List Slot}

set_option maxHeartbeats 1600000 in
def smalls (H n : ℕ) := {p ∈ n.divisors | index (base H) (Pack.span H) p}

set_option maxHeartbeats 1600000 in
theorem smalls_eq (H n) :
    smalls H n = n.primeFactors.filter (fun p => p ∈ Ioc (base H) (Pack.span H)) := by
  ext p
  rw [smalls,mem_filter,mem_filter,Nat.mem_divisors,Nat.mem_primeFactors,index]
  tauto

set_option maxHeartbeats 1600000 in
theorem smalls_card (x : index (base H) (Pack.span H) p) (f : p.Coprime m) (q : 0 < m) :
    #(smalls H (p*m)) = #(smalls H m) + 1 := by
  have b : p ∉ m.primeFactors := fun v =>
    (x.2.coprime_iff_not_dvd.mp f) (Nat.mem_primeFactors.mp v).2.1
  have a : p ∉ m.primeFactors.filter (fun p => p ∈ Ioc (base H) (Pack.span H)) :=
    fun v => b (mem_filter.mp v).1
  rw [smalls_eq,smalls_eq,Nat.primeFactors_mul x.2.ne_zero q.ne',x.2.primeFactors,
    singleton_union,filter_insert,ite_eq_left x.1,card_insert_of_notMem a]

set_option maxHeartbeats 1600000 in
def mids (N H j : ℕ) := tiles (base H) (Pack.span H) (mesh N j)
set_option maxHeartbeats 1600000 in
def midp (N H j : ℕ) := bandPrime (base H) (Pack.span H) (mesh N j)
set_option maxHeartbeats 1600000 in
def partners (N j : ℕ) := tiles 0 (16*N) (mesh N j)

set_option maxHeartbeats 1600000 in
structure Candidate (u : Input) (N H s t j : ℕ) (α : ℕ × ℕ) (m p : ℕ) : Prop where
  loc : p ∈ row (base H) (Pack.span H) (mesh N j) α
  prime : p.Prime
  odd : Odd m
  range : p*m ∈ Ioc s t
  good : Safe u N H s t (delta N j) (p*m)

set_option maxHeartbeats 1600000 in
def midCoef (u : Input) (N H s t j : ℕ) (α : ℕ × ℕ) (m : ℕ) :=
  pick (Candidate u N H s t j α m) (fun p => raw u N (p*m)/((#(smalls H m):ℝ)+1))

set_option maxHeartbeats 1600000 in
def packM (u : Input) (N H s t j : ℕ) (α β : ℕ × ℕ) : AF :=
  ⟨fun m => if m ∈ row 0 (16*N) (mesh N j) β then midCoef u N H s t j α m else 0,
    by simp [row]⟩

set_option maxHeartbeats 1600000 in
def middle (u : Input) (N H s t j : ℕ) :=
  ∑ α ∈ mids N H j, ∑ β ∈ partners N j,
    (midp N H j α * packM u N H s t j α β)

set_option maxHeartbeats 1600000 in
theorem packM_at (u N H s t j α β m) : packM u N H s t j α β m =
    if m ∈ row 0 (16*N) (mesh N j) β then midCoef u N H s t j α m else 0 := rfl

set_option maxHeartbeats 1600000 in
theorem packM_ne (v : packM u N H s t j α β m ≠ 0) :
    m ∈ row 0 (16*N) (mesh N j) β ∧
    ∃ p, Candidate u N H s t j α m p := by
  rw [packM_at] at v
  split at v
  · obtain ⟨i,t,_⟩ := pick_ne v
    exact ⟨‹_›,i,t⟩
  contradiction

set_option maxHeartbeats 1600000 in
theorem packM_collapse (u H s t j α) (w : m ∈ Ioc 0 (16*N)) :
    ∑ β ∈ partners N j, packM u N H s t j α β m = midCoef u N H s t j α m := by
  have y : keyCell (mesh N j) m ∈ partners N j := mem_image_of_mem _ w
  simp only [packM_at,row,mem_filter,w,true_and,sum_ite_eq,ite_eq_left y]

set_option maxHeartbeats 1600000 in
theorem middle_at (u H s t j) (r : n ∈ box (16*N)) :
    middle u N H s t j n =
      ∑ p ∈ smalls H n, midCoef u N H s t j (keyCell (mesh N j) p) (n/p) := by
  simp only [middle,sum_apply,conv]
  conv_lhs =>
    arg 2;ext i
    rw [sum_comm]
  rw [sum_comm,smalls,sum_filter]
  refine sum_congr rfl fun p z => ?_
  have b : n/p ∈ Ioc 0 (16*N) := mem_Ioc.mpr ⟨(dvd_part z).2.1,
    (Nat.div_le_self n p).trans (mem_Icc.mp r).2⟩
  simp_rw [←mul_sum,packM_collapse _ _ _ _ _ _ b]
  simp_rw [mul_comm (midp N H j _ p)]
  exact band_sum _ _ _ _ _

end Panel

end
end R124.Paper.Ray.Slab
end

-- R124Port.PanelMediumExact
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
namespace Panel
open Model
open Pack (Shape primeBand OnBand)
variable {N H X Y Q p q m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε δ C : ℝ}
variable {I J : Finset ℕ} {R : Beam N a} {F G : AF} {u : Input} {o : Knot}
variable {α β γ : ℕ × ℕ} {A B : List Slot}

namespace Frame
variable (e : Frame u N H s t j)
include e

set_option maxHeartbeats 1600000 in
theorem candidate_coprime (a : Candidate u N H s t j α m p) : p.Coprime m :=
  Clean.coprime a.good.clean a.prime (e.zlow.trans_lt (mem_Ioc.mp
    (mem_filter.mp a.loc).1).1)

set_option maxHeartbeats 1600000 in
theorem candidate_value (v : Candidate u N H s t j α m p) :
    midCoef u N H s t j α m = raw u N (p*m)/((#(smalls H m):ℝ)+1) := by
  refine pick_eq (i:=p) v (fun q t => ?_)
  have w := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt (mem_Ioc.mp v.range).1)
  exact congrArg (fun x => x/((#(smalls H m):ℝ)+1)) (raw_replace e.valid e.scale.big
    e.tiny w t.prime v.prime (e.candidate_coprime t) (e.candidate_coprime v)
    (row_near e.scale.big t.loc v.loc) t.good v.good)

set_option maxHeartbeats 1600000 in
theorem mid_amount (x : index (base H) (Pack.span H) p)
    (r : 0 < m) (z : Safe u N H s t (delta N j) (p*m)) :
    midCoef u N H s t j (keyCell (mesh N j) p) m =
      short s t (raw u N) (p*m) / (#(smalls H (p*m)):ℝ) := by
  let α := keyCell (mesh N j) p
  by_cases v : Candidate u N H s t j α m p
  · have g := e.candidate_value v
    rw [short_apply,ite_eq_left v.range,smalls_card x (e.candidate_coprime v) r,Nat.cast_add,
      Nat.cast_one]
    exact g
  have w : short s t (raw u N) (p*m) = 0 := by
    by_contra l
    obtain ⟨h,k⟩ := short_mem l
    have o : Odd m := Nat.coprime_two_right.mp
      (Nat.coprime_mul_iff_left.mp (Nat.coprime_two_right.mpr (e.raw_odd k))).2
    exact v ⟨bucket x.1 _,x.2,o,h,z⟩
  rw [w,zero_div]
  by_contra y
  obtain ⟨q,g,_⟩ := pick_ne y
  have f := (row_near e.scale.big g.loc (bucket x.1 _)).mul e.tiny
    (Near.refl e.tiny.1 m)
  exact v ⟨bucket x.1 _,x.2,g.odd,(f.same g.good.cut z.cut).mp g.range,z⟩

set_option maxHeartbeats 1600000 in
theorem mid_exact (r : n ∈ box (16*N)) (g : Safe u N H s t (delta N j) n) :
    middle u N H s t j n =
      if Top H n then 0 else short s t (raw u N) n := by
  rw [middle_at _ _ _ _ _ r]
  have z (p) (h : p ∈ smalls H n) :
      midCoef u N H s t j (keyCell (mesh N j) p) (n/p) =
        short s t (raw u N) n/(#(smalls H n):ℝ) := by
    obtain ⟨b,v⟩ := mem_filter.mp h
    have w := Nat.mul_div_cancel' (Nat.mem_divisors.mp b).1
    have y := e.mid_amount v (dvd_part b).2.1 (by rw [w];exact g)
    rwa [w] at y
  rw [sum_congr rfl z,sum_const,nsmul_eq_mul]
  by_cases v : Top H n
  · have a : smalls H n = ∅ := by
      refine eq_empty_of_forall_notMem fun p h => ?_
      obtain ⟨w,x⟩ := mem_filter.mp h
      exact (v _ x.2 (Nat.mem_divisors.mp w).1).not_ge (mem_Ioc.mp x.1).2
    simp [v,a]
  rw [ite_eq_right v]
  by_cases q : short s t (raw u N) n = 0
  · simp [q]
  have a : (smalls H n).Nonempty := by
    unfold Top at v
    push Not at v
    obtain ⟨p,x,y,t⟩ := v
    exact ⟨p,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨y,(positive q).ne'⟩,
      mem_Ioc.mpr ⟨e.raw_rough (short_mem q).2 x y,t⟩,x⟩⟩
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (card_pos.mpr a).ne')

set_option maxHeartbeats 1600000 in
theorem mid_fee (α m) :
    |midCoef u N H s t j α m| ≤ Real.log N * tau m^2 := by
  have g := pos e.scale.big
  refine pick_bound (by positivity) (fun p y => ?_)
  have h := e.cap _ (Nat.zero_lt_of_lt (mem_Ioc.mp y.range).1)
  rw [tau_mult (e.candidate_coprime y),tau_prime y.prime] at h
  rw [abs_div,abs_of_pos (by positivity : 0 < (#(smalls H m):ℝ)+1)]
  refine (div_le_self (abs_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (h.trans ?_)
  linarith only [mul_nonneg g.le (sq_nonneg (tau m))]

set_option maxHeartbeats 1600000 in
theorem mid_bound (q : n ∈ box (16*N)) :
    |middle u N H s t j n| ≤ Real.log N * tau n^3 := by
  rw [middle_at _ _ _ _ _ q]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have g := pos e.scale.big
  calc
    _ ≤ ∑ _ ∈ smalls H n, Real.log N * tau n^2 := by
      refine sum_le_sum fun d h => (e.mid_fee _ _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (tau_nn _) (dvd_part (mem_filter.mp h).1).2.2.2 _) g.le)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have z : (#(smalls H n):ℝ) ≤ tau n := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
      exact (mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ Real.log N * tau n^2)).trans_eq
        (by ring)

end Frame

end Panel

end
end R124.Paper.Ray.Slab
end

-- R124Port.PanelRange
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
namespace Panel
open Model
open Pack (Shape primeBand OnBand)
variable {N H X Y Q p q m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε δ C : ℝ}
variable {I J : Finset ℕ} {R : Beam N a} {F G : AF} {u : Input} {o : Knot}
variable {α β γ : ℕ × ℕ} {A B : List Slot}

set_option maxHeartbeats 1600000 in
theorem row_right (h : α ∈ tiles s t k) : last s t k α ≤ t :=
  (mem_Ioc.mp (mem_filter.mp (last_mem h)).1).2
set_option maxHeartbeats 1600000 in
theorem row_left (h : α ∈ tiles s t k) : s ≤ first s t k α - 1 := by
  have u := (mem_Ioc.mp (mem_filter.mp (first_mem h)).1).1
  omega

set_option maxHeartbeats 1600000 in
theorem row_narrow (p : 1 < N) (v : Tiny (delta N j)) (h : α ∈ tiles s t (mesh N j)) :
    2*last s t (mesh N j) α ≤ 3*first s t (mesh N j) α := by
  have w := cell_range h p
  have r := mul_le_mul_of_nonneg_right (show 1+delta N j ≤ 3/2 by linarith [v.2])
    (Nat.cast_nonneg (α:=ℝ) (first s t (mesh N j) α))
  exact_mod_cast (by linarith only [w,r] :
    2*(last s t (mesh N j) α:ℝ) ≤ 3*first s t (mesh N j) α)

set_option maxHeartbeats 1600000 in
theorem band_light (v : 0 < U) (y : α ∈ tiles s t (mesh N j)) (z : 2*last s t (mesh N j) α ≤ 2*(2*U))
    (b : first s t (mesh N j) α = U+1) (d : t ≤ 16*N) (g : Moving.limit H ≤ U) :
    Light H U (bandPrime s t (mesh N j) α) := by
  have m := first_le y
  rw [bandPrime,b,Nat.add_sub_cancel]
  have q : primeBand U (last s t (mesh N j) α) =
      piece H N .prime U (last s t (mesh N j) α) := by
    ext n
    apply Complex.ofReal_injective
    have a := congrFun (real_piece (N:=N) (t:=last s t (mesh N j) α) g) n
    rw [a]
    unfold primeBand
    rw [short_apply,prime_val,Dispersion.primeCut]
    split_ifs <;> simp_all
  rw [q]
  exact piece_light _ v le_rfl (by omega) (by omega) ((row_right y).trans d) g

set_option maxHeartbeats 1600000 in
theorem setup (e : Scale N H) (g : Middle H U) (h : H ≤ 16*(p*m)) (b : 2*(p*m) ≤ H)
    (y : U+1 ≤ p) (z : 2*p ≤ 3*(U+1)) (d : X ≤ m) (r : 2*m ≤ 3*X) :
    4 ≤ X ∧ H ≤ 10000000*(X-1)*U ∧ (X-1)*U ≤ H := by
  have t := Mid_pos e g
  have x : H ≤ 64*(X*(U+1)) := by
    have f := Nat.mul_le_mul z r
    linarith only [h,f,Nat.zero_le (X*(U+1))]
  have a : 4 ≤ X := by
    by_contra! l
    have q : (H:ℝ) ≤ 64*(X*(U+1)) := by exact_mod_cast x
    have c : (X:ℝ) ≤ 4 := by exact_mod_cast l.le
    have v := scale_times e (x:=0.334) (y:=1) (by norm_num)
    rw [Real.rpow_one] at v
    have j : (1024:ℝ) ≤ U := by exact_mod_cast t
    nlinarith only [q,mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ (U:ℝ)+1),g.2,v,j]
  have u := Nat.mul_le_mul (by omega : X ≤ 2*(X-1)) (by omega : U+1 ≤ 2*U)
  have w := Nat.mul_le_mul (show U ≤ p by omega) (show X-1 ≤ m by omega)
  refine ⟨a,?_,?_⟩
  · linarith only [x,u,Nat.zero_le ((X-1)*U)]
  linarith only [w,b,Nat.zero_le (p*m)]

set_option maxHeartbeats 1600000 in
def turn (N H j : ℕ) (α : ℕ × ℕ) := first (base H) (Pack.span H) (mesh N j) α - 1
set_option maxHeartbeats 1600000 in
def lengthM (N j : ℕ) (β : ℕ × ℕ) := first 0 (16*N) (mesh N j) β

namespace Frame
variable (e : Frame u N H s t j)
include e

set_option maxHeartbeats 1600000 in
theorem medium (w : α ∈ mids N H j) : Middle H (turn N H j α) := by
  refine ⟨(base_low e.scale).trans (Nat.cast_le.mpr (row_left w)),?_⟩
  exact (Nat.cast_le.mpr ((Nat.sub_le _ _).trans ((first_le w).trans (row_right w)))).trans
    (Pack.span_le H)

set_option maxHeartbeats 1600000 in
theorem light (w : α ∈ mids N H j) : Light H (turn N H j α) (midp N H j α) := by
  have l := Mid_pos e.scale (e.medium w)
  have z := Nat.sub_add_cancel (first_pos w)
  have y := row_narrow e.scale.big e.tiny w
  unfold turn at l ⊢
  refine band_light (by omega) w (by omega) z.symm e.span_top (e.zlow.trans (row_left w))

end Frame

end Panel

end
end R124.Paper.Ray.Slab
end

-- R124Port.PanelProduct
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
namespace Panel
open Model
open Pack (Shape primeBand OnBand)
variable {N H X Y Q p q m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε δ C : ℝ}
variable {I J : Finset ℕ} {R : Beam N a} {F G : AF} {u : Input} {o : Knot}
variable {α β γ : ℕ × ℕ} {A B : List Slot}

set_option maxHeartbeats 1600000 in
theorem box_rows (e : 1 < N) (z : Tiny (delta N j)) (h : α ∈ tiles s t (mesh N j))
    (g : m ∈ row s t (mesh N j) α) :
    first s t (mesh N j) α ≤ m ∧ 2*m ≤ 3*first s t (mesh N j) α := by
  rw [row_eq h,mem_Ioc] at g
  have := row_narrow e z h
  omega

set_option maxHeartbeats 1600000 in
theorem midp_row (x : α ∈ mids N H j) (g : midp N H j α p ≠ 0) :
    p ∈ row (base H) (Pack.span H) (mesh N j) α := by
  rw [midp,band_apply x] at g
  split at g
  · rename_i y
    exact mem_filter.mpr ⟨y.1.1,y.2⟩
  contradiction

namespace Frame
variable (e : Frame u N H s t j)
include e

set_option maxHeartbeats 1600000 in
theorem turn_row (x : α ∈ mids N H j)
    (g : p ∈ row (base H) (Pack.span H) (mesh N j) α) :
    turn N H j α+1 ≤ p ∧ 2*p ≤ 3*(turn N H j α+1) := by
  rw [turn,Nat.sub_add_cancel (first_pos x)]
  exact box_rows e.scale.big e.tiny x g

set_option maxHeartbeats 1600000 in
theorem setup_row (x : α ∈ mids N H j) (y : β ∈ partners N j)
    (g : packM u N H s t j α β m ≠ 0) :
    4 ≤ lengthM N j β ∧ H ≤ 10000000*(lengthM N j β-1)*turn N H j α ∧
      (lengthM N j β-1)*turn N H j α ≤ H := by
  obtain ⟨h,p,v⟩ := packM_ne g
  obtain ⟨b,c⟩ := e.turn_row x v.loc
  obtain ⟨q,r⟩ := box_rows e.scale.big e.tiny y h
  obtain ⟨a,d⟩ := mem_Ioc.mp v.range
  exact setup e.scale (e.medium x) (e.lower.trans (Nat.mul_le_mul_left _ a.le))
    ((Nat.mul_le_mul_left _ d).trans e.upper) b c q r

set_option maxHeartbeats 1600000 in
theorem row_top (x : α ∈ mids N H j) (g : packM u N H s t j α β m ≠ 0)
    (f : midp N H j α n ≠ 0) : m*n < H := by
  obtain ⟨_,p,v⟩ := packM_ne g
  have u := (e.turn_row x (midp_row x f)).2
  have w := (e.turn_row x v.loc).1
  have z := Nat.mul_le_mul_right m (show 2*n ≤ 3*p by omega)
  have b := (Nat.mul_le_mul_left 2 (mem_Ioc.mp v.range).2).trans e.upper
  linarith only [b,z,(Nat.zero_lt_of_lt (mem_Ioc.mp v.range).1)]

set_option maxHeartbeats 1600000 in
theorem mid_product (x : α ∈ mids N H j) (y : β ∈ partners N j)
    (g : packM u N H s t j α β m ≠ 0) (l : ℝ) :
    Product H (lengthM N j β-1) (turn N H j α) (l • packM u N H s t j α β)
      (midp N H j α) := by
  obtain ⟨a,b,c⟩ := e.setup_row x y g
  have v := e.medium x
  have w : 0 < turn N H j α := lt_of_lt_of_le (by decide) (Mid_pos e.scale v)
  refine ⟨b,c,w,(scale_ineq e.scale w).mp v.1,(scale_rev e.scale w).mp v.2,?_,
    e.light x,?_⟩
  · intro r h
    obtain ⟨k,p,t⟩ := packM_ne (right_ne_zero_of_mul (show l * packM u N H s t j α β r ≠ 0 from h))
    obtain ⟨q,d⟩ := box_rows e.scale.big e.tiny y k
    unfold lengthM at a ⊢
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,t.odd⟩
  intro r n h
  exact e.row_top x (β:=β) (right_ne_zero_of_mul (show l * packM u N H s t j α β r ≠ 0 from h))

set_option maxHeartbeats 1600000 in
theorem mid_cap (α β) : Bound 2 ((Real.log N)⁻¹ • packM u N H s t j α β) := by
  intro n
  have p := pos e.scale.big
  rw [scale_apply,abs_mul,abs_inv,abs_of_pos p,inv_mul_le_iff₀ p,packM_at]
  split
  · exact e.mid_fee _ _
  rw [abs_zero]; positivity

end Frame

end Panel

end
end R124.Paper.Ray.Slab
end

-- R124Port.PanelCharge
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
namespace Panel
open Model
open Pack (Shape primeBand OnBand)
variable {N H X Y Q p q m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε δ C : ℝ}
variable {I J : Finset ℕ} {R : Beam N a} {F G : AF} {u : Input} {o : Knot}
variable {α β γ : ℕ × ℕ} {A B : List Slot}

set_option maxHeartbeats 1600000 in
def Cost (R : Beam N a) (H c k : ℕ) : Prop :=
  ∀ {M U F G}, Product H M U F G → Bound 2 F → ‖pay R c (F*G)‖ ≤ saving N k

set_option maxHeartbeats 1600000 in
theorem recover (p : 1 < N) (F G : AF) :
    G*F = Real.log N • (((Real.log N)⁻¹ • F) * G) := by
  have y := Pack.mult_scale (Real.log N)⁻¹ 1 F G
  rw [one_smul,mul_one] at y
  rw [y,smul_smul,mul_inv_cancel₀ (pos p).ne',one_smul,mul_comm]

namespace Frame
variable (e : Frame u N H s t j)
include e

set_option maxHeartbeats 1600000 in
theorem mid_charge (x : α ∈ mids N H j) (y : β ∈ partners N j)
    (v : Cost R H c (k+1)) :
    ‖pay R c (midp N H j α * packM u N H s t j α β)‖ ≤ saving N k := by
  by_cases h : ∃ m, packM u N H s t j α β m ≠ 0
  · obtain ⟨m,f⟩ := h
    rw [recover e.scale.big]
    exact pay_factor e.scale.big (le_of_eq (abs_of_pos (pos e.scale.big)))
      (v (e.mid_product x y f _) (e.mid_cap _ _))
  push Not at h
  have z : packM u N H s t j α β = 0 := by ext;exact h _
  simp [z,pay,score,save_nn]

set_option maxHeartbeats 1600000 in
theorem mid_pay (v : Cost R H c (k+unitsCost j)) :
    ‖pay R c (middle u N H s t j)‖ ≤ saving N k := by
  have a := e.scale.big
  have b : 100 ≤ Real.log N := by linarith [e.big]
  refine pay_all _ _ _ _ a (mesh_cost a b e.span_top (base H) j) ?_
  intro α x
  refine pay_all _ _ _ _ a (mesh_cost a b le_rfl 0 j) ?_
  intro β y
  apply e.mid_charge x y
  rw [show k+(j+2)+(j+2)+1 = k+unitsCost j by unfold unitsCost;omega]
  exact v

end Frame

set_option maxHeartbeats 1600000 in
def combined (u : Input) (N H s t j : ℕ) :=
  middle u N H s t j + (single u N H s t j + double u N H s t j)

set_option maxHeartbeats 1600000 in
theorem fit_triangle (l : 4 ≤ x) (y₀ : 1 ≤ y) {r v w z : ℝ}
    (a : |r| ≤ x/16*y^2) (b : |v| ≤ x*y^3)
    (c : |w| ≤ x) (d : |z| ≤ x*y) :
    |r-(v+(w+z))| ≤ x^2*y^3 := by
  refine (abs_sub _ _).trans ((add_le_add a ((abs_add_le _ _).trans (add_le_add b
    ((abs_add_le _ _).trans (add_le_add c d))))).trans ?_)
  have p : 0 ≤ x := by linarith
  have q := mul_le_mul_of_nonneg_left (one_le_pow₀ y₀ (n:=3)) p
  have r₁ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ y₀ (by decide : 1 ≤ 3)) p
  have r₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ y₀ (by decide : 2 ≤ 3)) p
  have r₃ := mul_le_mul_of_nonneg_right l (show 0 ≤ x*y^3 from mul_nonneg p (pow_nonneg (by linarith) _))
  rw [pow_one] at r₁
  linarith

namespace Frame
variable (e : Frame u N H s t j)
include e

set_option maxHeartbeats 1600000 in
theorem exact_tile (r : n ∈ box (16*N)) (v : Safe u N H s t (delta N j) n) :
    combined u N H s t j n = short s t (raw u N) n := by
  rw [combined,add_apply,e.mid_exact r v,e.safe_high v]
  split <;> simp

set_option maxHeartbeats 1600000 in
theorem full_noise (w : Almost N b (Safe u N H s t (delta N j))) :
    Noise N 3 2 b (short s t (raw u N) - combined u N H s t j) := by
  obtain ⟨I,r,h,f⟩ := w
  refine ⟨fun n y => ?_,I,r,h,fun n g t _ => ?_⟩
  · have a := (mem_Icc.mp y).1
    rw [sub_apply,combined,add_apply,add_apply]
    refine fit_triangle (by linarith [e.big]) (tau_ge a) ?_ (e.mid_bound y)
      (e.single_bound n) (e.double_bound n)
    rw [short_apply]
    split
    · exact e.cap n a
    rw [abs_zero]
    exact (abs_nonneg _).trans (e.cap n a)
  rw [sub_apply,e.exact_tile g (f n g t),sub_self,abs_zero,zero_mul]
  exact pow_nonneg (tau_nn _) _

end Frame

end Panel

end
end R124.Paper.Ray.Slab
end

-- R124Port.PanelResult
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
namespace Panel
open Model
open Pack (Shape primeBand OnBand)
variable {N H X Y Q p q m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε δ C : ℝ}
variable {I J : Finset ℕ} {R : Beam N a} {F G : AF} {u : Input} {o : Knot}
variable {α β γ : ℕ × ℕ} {A B : List Slot}

set_option maxHeartbeats 1600000 in
theorem combine {v w x y : ℂ} (l : 2 ≤ Real.log N) (p : 1 < N)
    (a : ‖v-(w+(x+y))‖ ≤ saving N (k+2)) (b : ‖w‖ ≤ saving N (k+2))
    (c : ‖x‖ ≤ saving N (k+2)) (d : ‖y‖ ≤ saving N (k+2)) :
    ‖v‖ ≤ saving N k := by
  have z := save_two l p (k+1)
  have r := save_two l p k
  linarith only [norm_le_norm_sub_add v (w+(x+y)),norm_add_le w (x+y),norm_add_le x y,
    a,b,c,d,z,r]

set_option maxHeartbeats 1600000 in
theorem square_segment (v : u ∈ models) : SegmentLaw (raw u) := by
  intro k
  obtain ⟨b,f⟩ := noise_card (k+2) 3 2
  let j := b+3
  obtain ⟨d,g⟩ := Pack.band_event (k+2+unitsCost j)
  obtain ⟨r,h⟩ := product_event (k+2+unitsCost j) 2
  refine ⟨max d r,?_⟩
  filter_upwards [f,safe_event b u,frame_event v,g,h] with
    N e₁ e₂ e₃ e₄ e₅ a m n R w H x c y s t l z q
  have E : Frame u N H s t j := e₃ x l z q (by unfold j;omega)
  have A := e₁ n R c _ (E.full_noise (e₂ x (le_refl (b+3)) s t))
  simp only [pay_sub,combined,pay_add] at A
  have B : OnBand R H c (k+2+unitsCost j) := e₄ m n R (w.lower (le_max_left _ _) E.lp) x y
  have C : Cost R H c (k+2+unitsCost j) :=
    e₅ m n R (w.lower (le_max_right _ _) E.lp) x y
  exact combine (by linarith [E.big]) x.big A (E.mid_pay C) (E.single_pay B) (E.double_pay B)

set_option maxHeartbeats 1600000 in
theorem actual_square (b : u ∈ models) : Law (actualModel u) := by
  refine (square_segment b).law (fun _ _ _ => rfl) 2 ?_
  obtain ⟨C,_,r⟩ := raw_cap b
  filter_upwards [log_event C,eventually_gt_atTop 1] with N t g n q
  exact (r g n (mem_Icc.mp q).1).trans (mul_le_mul_of_nonneg_right t (sq_nonneg _))

set_option maxHeartbeats 1600000 in
theorem actual_square_distribution (hg : Center.PrimitiveGRH) (b : u ∈ models) :
    Narrow.Companion.LargeSquares b := square_result hg b (actual_square b)

open Center

set_option maxHeartbeats 1600000 in
structure Remaining : Prop where
  localFactors : Center.FiniteLocal
  diagonal : momentD W weight ≤ 1.32
  differences : Upper mainOff 1.00934
  numbers : ∀ u ∈ models, Subtable.small u.pos = true → Rough.RangeTest u

set_option maxHeartbeats 1600000 in
theorem finish (hg : Center.PrimitiveGRH) (h : Remaining) : Existence :=
  Ray.result hg ⟨h.localFactors,h.diagonal,h.differences,actual_prime,
    fun _ b _ => actual_square b,h.numbers⟩

end Panel

end
end R124.Paper.Ray.Slab
end

-- R124Port.TowerEntry
section
namespace R124.Paper.Tower
open Finset Filter Local Center
open scoped Topology Classical
noncomputable section
variable {q d w a b c r s t p n m i j k L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {v : Option ℕ} {ij : Pair} {P : ℕ → Prop} {f : ℕ → ℝ}

set_option maxHeartbeats 1200000 in
def turn (v : Option ℕ) {q : ℕ} (x : ZMod q) : ZMod q :=
  match v with
  | none => x
  | some n => n-x

set_option maxHeartbeats 1200000 in
theorem turn_sq (v) (x : ZMod q) : turn v (turn v x) = x := by
  cases v <;> simp [turn]

set_option maxHeartbeats 1200000 in
theorem turn_sum [NeZero q] (v) (f : ZMod q → ℝ) : (∑ x, f (turn v x)) = ∑ x, f x := by
  cases v with
  | none => rfl
  | some a => exact reflect f a

set_option maxHeartbeats 1200000 in
theorem turn_eq (v) (x y : ZMod q) : turn v x = y ↔ x = turn v y :=
  ⟨fun h => by rw [←h,turn_sq],fun h => by rw [h,turn_sq]⟩

set_option maxHeartbeats 1200000 in
def cap (q : ℕ) : ℝ := (q:ℝ)/q.totient
set_option maxHeartbeats 1200000 in
def air (x : ZMod q) : ℝ := if IsUnit x then cap q else 0
set_option maxHeartbeats 1200000 in
def col (i : ℕ) (x : ZMod q) := weight x.val * air (x-2^i)

set_option maxHeartbeats 1200000 in
def entry (q : ℕ) [NeZero q] (v : Option ℕ) (i j : ℕ) : ℝ :=
  (∑ x : ZMod q, col i x * col j (turn v x))/q

set_option maxHeartbeats 1200000 in
def total (q : ℕ) [NeZero q] (v : Option ℕ) : ℝ :=
  (∑ x : ZMod q, profile q x * profile q (turn v x))/q

set_option maxHeartbeats 1200000 in
theorem switch [NeZero q] (v i j) : entry q v i j = entry q v j i := by
  have h := turn_sum v (fun x : ZMod q => col i x * col j (turn v x))
  simp only [turn_sq] at h
  rw [entry,entry,← h]
  simp_rw [mul_comm (col i _)]

set_option maxHeartbeats 1200000 in
theorem air_nn (x : ZMod q) : 0 ≤ air x := by unfold air cap;split <;> positivity

set_option maxHeartbeats 1200000 in
theorem cap_nn (q) : 0 ≤ cap q := by unfold cap;positivity

set_option maxHeartbeats 1200000 in
theorem col_nn (i) (x : ZMod q) : 0 ≤ col i x :=
  mul_nonneg (by linarith only [(actual_bounds x.val).1]) (air_nn _)

set_option maxHeartbeats 1200000 in
theorem col_cap (i) (x : ZMod q) : col i x ≤ 700*cap q := by
  have r : air (x-2^i) ≤ cap q := by unfold air;split;exact le_rfl;exact cap_nn _
  exact mul_le_mul (actual_bounds _).2 r (air_nn _) (by norm_num)

set_option maxHeartbeats 1200000 in
theorem entry_nn [NeZero q] (v i j) : 0 ≤ entry q v i j :=
  div_nonneg (sum_nonneg (fun _ _ => mul_nonneg (col_nn _ _) (col_nn _ _))) (Nat.cast_nonneg _)

set_option maxHeartbeats 1200000 in
def peak (q) := (700*cap q)^2

set_option maxHeartbeats 1200000 in
theorem entry_cap [NeZero q] (v i j) : entry q v i j ≤ peak q := by
  have h := Nat.cast_pos (α:=ℝ) |>.mpr (NeZero.pos q)
  rw [entry,div_le_iff₀ h,mul_comm]
  calc
    _ ≤ ∑ _x : ZMod q, peak q := by
      refine sum_le_sum fun x _ => ?_
      rw [peak,sq]
      exact mul_le_mul (col_cap _ _) (col_cap _ _) (col_nn _ _)
        (mul_nonneg (by norm_num) (cap_nn _))
    _ = _ := by simp [ZMod.card]

set_option maxHeartbeats 1200000 in
theorem col_mean [NeZero q] (x : ZMod q) :
    (∑ i ∈ box q.totient, col i x) / q.totient = profile q x := by
  have h (i : ℕ) : IsUnit (x-2^i) ↔ (x.val+q-2^i % q).Coprime q := by
    rw [shift_unit,Nat.cast_pow,Nat.cast_ofNat]
  simp only [col,air,h,←mul_sum,←sum_filter,sum_const,nsmul_eq_mul,profile,localDensity,cap]
  ring

set_option maxHeartbeats 1200000 in
def avg (L : ℕ) (f : ℕ → ℝ) := (∑ i ∈ box L, f i)/L

set_option maxHeartbeats 1200000 in
theorem total_mean [NeZero q] (v) :
    avg q.totient (fun i => avg q.totient (entry q v i)) = total q v := by
  unfold avg entry total
  simp_rw [← sum_div]
  conv_lhs =>
    arg 1;arg 1;arg 1;arg 2;ext i
    rw [sum_comm]
  rw [sum_comm]
  simp_rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [←sum_div,←mul_sum,←sum_mul,←col_mean]
  ring

end
end R124.Paper.Tower
end

-- R124Port.TowerCRT
section
namespace R124.Paper.Tower
open Finset Filter Local Center
open scoped Topology Classical
noncomputable section
variable {q d w a b c r s t p n m i j k L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {v : Option ℕ} {ij : Pair} {P : ℕ → Prop} {f : ℕ → ℝ}

variable [NeZero q] [NeZero p]

set_option maxHeartbeats 1200000 in
theorem cast_period (h : W ∣ q) (x : ZMod (q*p)) (t : q.Coprime p) :
    weight x.val = weight (ZMod.chineseRemainder t x).1.val := by
  apply weight_period
  apply Nat.ModEq.of_dvd h
  rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  have a := map_natCast (ZMod.chineseRemainder t) x.val
  rw [ZMod.natCast_zmod_val] at a
  exact (congrArg Prod.fst a).symm

omit [NeZero q] [NeZero p] in
set_option maxHeartbeats 1200000 in
theorem turn_crt (v) (x : ZMod (q*p)) (t : q.Coprime p) :
    ZMod.chineseRemainder t (turn v x) =
    (turn v (ZMod.chineseRemainder t x).1,turn v (ZMod.chineseRemainder t x).2) := by
  cases v <;> simp [turn]; rfl

set_option maxHeartbeats 1200000 in
theorem air_crt (x : ZMod (q*p)) (t : q.Coprime p) :
    air x = air (ZMod.chineseRemainder t x).1 * air (ZMod.chineseRemainder t x).2 := by
  have eq : IsUnit x ↔ IsUnit (ZMod.chineseRemainder t x) := by
    refine ⟨fun h => h.map _,fun h => ?_⟩
    simpa using h.map (ZMod.chineseRemainder t).symm
  simp only [air,eq,Prod.isUnit_iff]
  simp only [cap,Nat.totient_mul t,Nat.cast_mul]
  by_cases a : IsUnit (ZMod.chineseRemainder t x).1 <;>
    by_cases b : IsUnit (ZMod.chineseRemainder t x).2 <;> simp [a,b,div_mul_div_comm]

set_option maxHeartbeats 1200000 in
theorem col_crt (h : W ∣ q) (x : ZMod (q*p)) (t : q.Coprime p) (i) :
    col i x = col i (ZMod.chineseRemainder t x).1 *
      air ((ZMod.chineseRemainder t x).2-2^i) := by
  rw [col,col,cast_period h x t,air_crt _ t]
  have r : ZMod.chineseRemainder t 2 = (2,2) := by
    rw [←Nat.cast_ofNat (n:=2),map_natCast]
    apply Prod.ext <;> simp
  simp [r,mul_assoc]

set_option maxHeartbeats 1200000 in
def pairLocal (p : ℕ) [NeZero p] (v : Option ℕ) (i j : ℕ) :=
  (∑ x : ZMod p, air (x-2^i)*air (turn v x-2^j))/p

set_option maxHeartbeats 1200000 in
theorem entry_crt (h : W ∣ q) (t : q.Coprime p) (v i j) :
    entry (q*p) v i j = entry q v i j * pairLocal p v i j := by
  have eq (x : ZMod (q*p)) : col i x * col j (turn v x) =
      (col i (ZMod.chineseRemainder t x).1 * col j (turn v (ZMod.chineseRemainder t x).1)) *
      (air ((ZMod.chineseRemainder t x).2-2^i)*air (turn v (ZMod.chineseRemainder t x).2-2^j)) := by
    rw [col_crt h x t,col_crt h _ t,turn_crt]
    dsimp;ring
  let g := fun x : ZMod q × ZMod p =>
    col i x.1 * col j (turn v x.1) * (air (x.2-2^i)*air (turn v x.2-2^j))
  have a : ∑ x, g (ZMod.chineseRemainder t x) = ∑ x, g x :=
    (ZMod.chineseRemainder t).toEquiv.sum_comp g
  simp only [g] at a
  simp only [entry,pairLocal,eq]
  rw [a,Fintype.sum_prod_type,Nat.cast_mul,div_mul_div_comm,sum_mul_sum]

set_option maxHeartbeats 1200000 in
theorem omit_pair (x y : ZMod p) :
    (∑ z : ZMod p, (if z=x then 0 else (1:ℝ))*(if z=y then 0 else 1)) =
       (p:ℝ)-2+Euler.mark (x=y) := by
  have a (z : ZMod p) :
      (if z=x then 0 else (1:ℝ))*(if z=y then 0 else 1) =
        1-(if z=x then 1 else 0)-(if z=y then 1 else 0)+(if z=x then (if z=y then 1 else 0) else 0) := by
    by_cases r : z=x <;> by_cases s : z=y <;> simp [r,s]
  simp only [a,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  simp [Euler.mark];ring

set_option maxHeartbeats 1200000 in
def hit (v : Option ℕ) (p i j : ℕ) := turn v ((2:ZMod p)^i) = (2:ZMod p)^j

set_option maxHeartbeats 1200000 in
theorem hit_symm (v p i j) : hit v p i j ↔ hit v p j i := by
  rw [hit,hit,turn_eq,eq_comm]

set_option maxHeartbeats 1200000 in
def liftFactor (p : ℕ) (P : Prop) := ((p:ℝ)-2 + Euler.mark P) * (p:ℝ)/((p:ℝ)-1)^2

set_option maxHeartbeats 1200000 in
theorem local_eq (hp : p.Prime) (v i j) :
    pairLocal p v i j = liftFactor p (hit v p i j) := by
  have : Fact p.Prime := ⟨hp⟩
  have e (x y : ZMod p) : air (x-y) = (if x=y then 0 else (1:ℝ))*cap p := by
    simp only [air,isUnit_iff_ne_zero,ne_eq,sub_eq_zero]
    split_ifs <;> simp_all
  have w (x : ZMod p) : turn v x = 2^j ↔ x = turn v (2^j) := turn_eq v x _
  have a : (p:ℝ) ≠ 0 := (Nat.cast_pos.mpr hp.pos).ne'
  simp only [pairLocal,e,w]
  simp_rw [mul_mul_mul_comm _ (cap p) _ (cap p),←sum_mul,omit_pair]
  rw [liftFactor,hit,turn_eq,cap,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
  field_simp

end
end R124.Paper.Tower
end

-- R124Port.TowerCore
section
namespace R124.Paper.Tower
open Finset Filter Local Center
open scoped Topology Classical
noncomputable section
variable {q d w a b c r s t p n m i j k L M N T K J Y z : ℕ} {x y A B C δ ε : ℝ}
variable {S U : Finset ℕ} {v : Option ℕ} {ij : Pair} {P : ℕ → Prop} {f : ℕ → ℝ}

set_option maxHeartbeats 1200000 in
scoped instance core_ne : NeZero W := ⟨W_pos.ne'⟩

set_option maxHeartbeats 1200000 in
def extra (S : Finset ℕ) := ∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬p ∣ W
set_option maxHeartbeats 1200000 in
def stage (S : Finset ℕ) := W * max 1 (Euler.pack S)
set_option maxHeartbeats 1200000 in
def factors (S : Finset ℕ) (v : Option ℕ) (i j : ℕ) :=
  ∏ p ∈ S, liftFactor p (hit v p i j)

set_option maxHeartbeats 1200000 in
instance stage_ne (S) : NeZero (stage S) :=
  ⟨(Nat.mul_pos W_pos (le_max_left 1 (Euler.pack S))).ne'⟩

set_option maxHeartbeats 1200000 in
theorem core_dvd (S) : W ∣ stage S := dvd_mul_right _ _

set_option maxHeartbeats 1200000 in
theorem extra.sub (e : extra S) (s : U ⊆ S) : extra U := fun p h => e p (s h)

set_option maxHeartbeats 1200000 in
theorem extra.sound (e : extra S) : Euler.sound S := fun p h => (e p h).1

set_option maxHeartbeats 1200000 in
theorem extra.eqn (e : extra S) : stage S = W * Euler.pack S :=
  by rw [stage,max_eq_right e.sound.pos]

set_option maxHeartbeats 1200000 in
theorem extra.odd (e : extra S) : Nat.Coprime 2 (stage S) := by
  rw [e.eqn,Nat.coprime_mul_iff_right]
  refine ⟨W_odd,Nat.Coprime.prod_right fun p h => ?_⟩
  exact (Nat.coprime_primes Nat.prime_two (e p h).1).mpr (e p h).2.1.ne

set_option maxHeartbeats 1200000 in
theorem extra.step (e : extra S) (s : U ⊆ S) : stage U ∣ stage S := by
  rw [e.eqn,(e.sub s).eqn]
  exact Nat.mul_dvd_mul_left W (prod_dvd_prod_of_subset _ _ _ s)

set_option maxHeartbeats 1200000 in
theorem extra.contains (e : extra S) (s : p ∈ S) : p ∣ stage S := by
  rw [e.eqn]
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem id s) _

set_option maxHeartbeats 1200000 in
theorem extra.lift (e : extra S) (v i j) :
    entry (stage S) v i j = entry W v i j * factors S v i j := by
  induction S using Finset.induction_on with
  | empty =>
    have h : stage ∅ = W := by simp [stage,Euler.pack]
    simp [h,factors]
  | @insert p S x ih =>
    have g := e.sub (subset_insert p S)
    obtain ⟨hp,_,z⟩ := e p (mem_insert_self _ _)
    have : NeZero p := ⟨hp.ne_zero⟩
    have y : (stage S).Coprime p := by
      rw [g.eqn,Nat.coprime_mul_iff_left]
      exact ⟨(hp.coprime_iff_not_dvd.mpr z).symm,(g.sound.coprime hp x).symm⟩
    have f : stage (insert p S) = stage S*p := by
      rw [e.eqn,g.eqn,Euler.pack_insert x,mul_comm p,mul_assoc]
    have h : factors (insert p S) v i j = liftFactor p (hit v p i j)*factors S v i j := prod_insert x
    simp only [f]
    rw [entry_crt (core_dvd S) y,local_eq hp,ih g,h]
    ring

set_option maxHeartbeats 1200000 in
theorem two_period (g : Nat.Coprime 2 q) : (2:ZMod q)^q.totient = 1 := by
  simpa using (ZMod.natCast_eq_natCast_iff _ _ q).mpr (Nat.ModEq.pow_totient g)

set_option maxHeartbeats 1200000 in
theorem two_same (g : Nat.Coprime 2 q) (e : i ≡ j [MOD q.totient]) :
    (2:ZMod q)^i = 2^j := by
  have a := orderOf_dvd_of_pow_eq_one (two_period g)
  rw [←pow_mod_orderOf (2:ZMod q) i,←pow_mod_orderOf (2:ZMod q) j]
  exact congrArg ((2:ZMod q)^·) (Nat.ModEq.of_dvd a e)

set_option maxHeartbeats 1200000 in
theorem mod_single (b : 0 < p) (g : Nat.Coprime 2 p) (v i) :
    Single (hit v p i) (orderOf (2:ZMod p)) := by
  have f := isOfFinOrder_iff_pow_eq_one.mpr ⟨p.totient,Nat.totient_pos.mpr b,two_period g⟩
  intro a h j
  unfold hit at *
  rw [h,eq_comm,f.pow_eq_pow_iff_modEq]

set_option maxHeartbeats 1200000 in
theorem base_period (v i) (e : j ≡ k [MOD W.totient]) :
    entry W v i j = entry W v i k := by
  simp only [entry,col,two_same W_odd e]

set_option maxHeartbeats 1200000 in
theorem Wφ : 0 < W.totient := Nat.totient_pos.mpr W_pos

end
end R124.Paper.Tower
end
