import Conjectures.Goldbach.LinnikThreeUnconditional.Divisor03
import Conjectures.SieveParity.KloostermanGeneralWeilBound
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part011
import Conjectures.Goldbach.LinnikThreeUnconditional.Basic03
import Conjectures.Goldbach.LinnikThreeUnconditional.Residue02
import Conjectures.Goldbach.LinnikThreeUnconditional.Residue01
import Conjectures.Goldbach.LinnikThreeUnconditional.Residue03
import Conjectures.Goldbach.LinnikThreeUnconditional.Divisor01
import Conjectures.Goldbach.LinnikThreeUnconditional.Divisor02

-- R124Port.CutMargin
section
namespace R124.Paper.Cut
open Finset Filter MeasureTheory Wedge Minor Major Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open Model
open scoped ArithmeticFunction.vonMangoldt
variable {N t s n d m j u k q Z M U S B A w b : ℕ} {v C L x ε η : ℝ}
variable {χ : DirichletCharacter ℂ q} {f g : ℕ → ℂ} {I J : Finset ℕ}
variable {z : ℂ} {u₀ : ℕ → ℝ}

variable {D H : ℕ}

set_option maxHeartbeats 1200000 in
theorem compact (p : 0 < C) (l : 2 ≤ Real.log N) (v : 16*C+16 ≤ Real.log N)
    (u : N ≤ 2*H)
    (z : height N^(8+4*D) ≤ Z) :
    4*price (C*Real.log N^2) N Z*N ≤ (H:ℝ)/(↑(height N^D:ℕ):ℝ)^2 := by
  let T := height N
  have q : 1+Real.log N ≤ (T:ℝ) := Nat.le_ceil _
  have t : 0 < T := (height_bound l).1
  have a : 0 < Z := (pow_pos t _).trans_le z
  have r : (T:ℝ)^(4+2*D) ≤ Real.sqrt Z := by
    apply Real.le_sqrt_of_sq_le
    rw [←pow_mul,show (4+2*D)*2=8+4*D by omega]
    exact_mod_cast z
  have e : (N:ℝ) ≤ 2*H := by exact_mod_cast u
  have j : 0 ≤ Real.log N := by linarith
  have w : 16*C+16 ≤ (T:ℝ) := by linarith
  have b : Real.log N ≤ (T:ℝ) := by linarith
  have y : 8 * (2 * (C * Real.log N^2) + 2 * Real.log N^2) *
      (1+Real.log N)*((T:ℝ)^D)^2 ≤ Real.sqrt Z := by
    calc
      _ = (16*C+16) * Real.log N^2 * (1+Real.log N) * ((T:ℝ)^D)^2 := by ring
      _ ≤ (T:ℝ) * (T:ℝ)^2 * T * ((T:ℝ)^D)^2 := by gcongr
      _ = (T:ℝ)^(4+2*D) := by rw [pow_add,mul_comm 2 D,pow_mul];ring
      _ ≤ _ := r
  refine (mul_le_mul_of_nonneg_left e (show 0 ≤ 4*price (C*Real.log N^2) N Z from
    mul_nonneg (by norm_num) (price_nn (by positivity) (by linarith) _))).trans ?_
  unfold price
  rw [Nat.cast_pow]
  change _ ≤ (H:ℝ)/((T:ℝ)^D)^2
  rw [show 4 * ((2 * (C * Real.log N ^ 2) + 2 * Real.log N ^ 2) / Real.sqrt Z *
    (1+Real.log N)) * (2*H) =
    (8 * (2 * (C * Real.log N^2) + 2 * Real.log N^2) *
      (1+Real.log N)*H) / Real.sqrt Z by ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) H)]

set_option maxHeartbeats 1200000 in
def exponent (A j : ℕ) := 8+4*(2*A+1+2^(2*j))

set_option maxHeartbeats 1200000 in
theorem small_enough (l : 2 ≤ Real.log N) (u : height N^(exponent A j) ≤ Z) :
    height N^(2*A+1+2^(2*j)) ≤ Z :=
  (Nat.pow_le_pow_right (height_bound l).1 (by unfold exponent;omega)).trans u

set_option maxHeartbeats 1200000 in
theorem weighted_class (hg : Center.PrimitiveGRH) (A j k : ℕ) (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ {M H s t w S b Z : ℕ} {v : ℝ} {z : ℂ}
    {f : ℕ → ℂ} {u₀ : ℕ → ℝ},
    N ≤ 2*H → H ≤ N → s ≤ t → t ≤ N → M ≤ s+1 → t < M+H →
    0 < w → 0 < S → b ∈ units w → (↑(w*S:ℕ):ℝ) ≤ (N:ℝ)^(1-η) →
    height N^(exponent A j) ≤ Z → |v| ≤ (N:ℝ)^k → Data f z → Attenuate u₀ →
    (∀ n ∈ Ioc s t, ‖atom Z f u₀ v n‖ ≤ 1) →
    fixedClass (Ico M (M+H)) (part s t (atom Z f u₀ v)) w b j S ≤
      4*(H:ℝ)^2/(Real.log N)^A := by
  obtain ⟨C,p,r⟩ := lambda_bound hg k
  let d := 2*A+1+2^(2*j)
  have lt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [r,length_ok d he,lt.eventually_ge_atTop 2,lt.eventually_ge_atTop (16*C+16)]
    with N h lengths l y
  change 2 ≤ Real.log N at l
  change 16*C+16 ≤ Real.log N at y
  intro M H s t w S b Z v z f u₀ xl lx st tx ms tl hw hS hu pow u a g b₀ b₁
  have hq := lengths w S H xl pow
  have pw := Nat.mul_pos hw hS
  have ts : w*S ≤ N :=
    (Nat.le_mul_of_pos_right _ (pow_pos (height_bound l).1 d)).trans (hq.trans lx)
  have bN := (Nat.le_mul_of_pos_left _ pw).trans (hq.trans lx)
  have ht : ht (w*S) ≤ height N :=
    le_trans (b:=ht N) (add_le_add le_rfl (Real.log_le_log (by exact_mod_cast pw)
       (by exact_mod_cast ts))) (Nat.le_ceil _)
  have hi : Ioc s t ⊆ Ico M (M+H) := by intro n hn;simp only [mem_Ioc] at hn;exact mem_Ico.mpr (by omega)
  have v' := small_enough l u
  have zp := (pow_pos (height_bound l).1 _).trans_le v'
  have sw := small h (by positivity) (by linarith : 1 ≤ Real.log N)
    tx a zp g b₀ st hi v' bN
  have cap : ∀ n ∈ Ico M (M+H), ‖part s t (atom Z f u₀ v) n‖ ≤ 1 := by
    intro n _
    unfold part
    split
    · exact b₁ _ ‹_›
    simp
  have fee := compact (D:=d) p l y xl u
  refine (saving A j cap sw hw hu ht rfl fee hq).trans ?_
  have lp : 0 < Real.log N := by linarith
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos lp _)
    (pow_le_pow_left₀ lp.le (height_bound l).2.2 A)

end
end R124.Paper.Cut
end

-- R124Port.CutBlocks
section
namespace R124.Paper.Cut
open Finset Filter MeasureTheory Wedge Minor Major Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open Model
open scoped ArithmeticFunction.vonMangoldt
variable {N t s n d m j u k q Z M U S B A w b : ℕ} {v C L x ε η : ℝ}
variable {χ : DirichletCharacter ℂ q} {f g : ℕ → ℂ} {I J : Finset ℕ}
variable {z : ℂ} {u₀ : ℕ → ℝ}

variable {P : Bad.Block} {c : Bad.Coeff} {β : ℕ → ℕ → ℂ}

set_option maxHeartbeats 1200000 in
def bulk (N : ℕ) := Ico 1 (1+N)
set_option maxHeartbeats 1200000 in
def agrees (P : Bad.Block) (g f : ℕ → ℂ) :=
  ∀ n ∈ bulk (2*P.U), (if n ∈ P.ns then g n else 0) = f n

set_option maxHeartbeats 1200000 in
theorem variance_agree (a : agrees P g f) (r : ℕ) :
    variance P.ns g r = variance (bulk (2*P.U)) f r := by
  have y : (bulk (2*P.U)).filter (fun n => n ∈ P.ns) = P.ns := by
    ext n
    apply mem_filter.trans
    exact and_iff_right_of_imp fun h => mem_Ico.mpr
      ⟨Bad.Block.np h,by have := (P.n n h).2.1;omega⟩
  have w (b : ℕ → Prop) [DecidablePred b] :
      (∑ n ∈ P.ns, if b n then g n else 0) =
      ∑ n ∈ bulk (2*P.U), if b n then f n else 0 := by
    rw [←y,sum_filter]
    refine sum_congr rfl fun n h => ?_
    rw [←a n h]
    split_ifs <;> rfl
  have r₀ : Dispersion.mean P.ns g r = Dispersion.mean (bulk (2*P.U)) f r := by
    unfold Dispersion.mean;rw [w (fun n => n.Coprime r)]
  unfold variance
  rw [r₀]
  exact sum_congr rfl fun i _ => by rw [row,w (fun n => n % r=i),row]

set_option maxHeartbeats 1200000 in
theorem spread_fixed (a : agrees P g (restrictTo w b f))
    (co : ∀ k ∈ P.ks, w.Coprime k) :
    P.spread g ≤ fixedClass (bulk (2*P.U)) f w b 2 (4*P.K) := by
  have u : P.ks ⊆ {k ∈ Icc 1 (4*P.K) | w.Coprime k} :=
    fun k hk => mem_filter.mpr ⟨mem_Icc.mpr ⟨Bad.Block.kp' hk,(P.k _ hk).2.1⟩,co k hk⟩
  simp only [Bad.Block.spread,fixedClass,Dispersion.weighted,variance_agree a]
  exact sum_le_sum_of_subset_of_nonneg u fun _ _ _ => mul_nonneg (sq_nonneg _) (var_nonneg _ _ _)

set_option maxHeartbeats 1200000 in
def strand (N Z k : ℕ) (f : ℕ → ℂ) :=
  ∃ s t, 1 ≤ s ∧ s ≤ t ∧ t ≤ N ∧ (f = primeCut s t ∨
    ∃ (g : ℕ → ℂ) (z : ℂ) (h : ℕ → ℝ) (v : ℝ), Data g z ∧ Attenuate h ∧
      |v| ≤ (N:ℝ)^k ∧ (∀ n ∈ Ioc s t, ‖atom Z g h v n‖ ≤ 1) ∧
      f = part s t (atom Z g h v))

set_option maxHeartbeats 1200000 in
theorem strand_class (hg : Center.PrimitiveGRH) (A k : ℕ) (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ {w S b Z : ℕ} {f : ℕ → ℂ},
    0 < w → 0 < S → b ∈ units w → (↑(w*S:ℕ):ℝ) ≤ (N:ℝ)^(1-η) →
    height N^(exponent A 2) ≤ Z → strand N Z k f →
    fixedClass (bulk N) f w b 2 S ≤ 4*(N:ℝ)^2/Real.log N^A := by
  filter_upwards [primes_fixed_class hg A 2 he,weighted_class hg A 2 k he] with N a c
  rintro w S b Z f hw hS hu pow u ⟨s,t,sp,st,tx,e⟩
  rcases e with rfl|⟨g,z,h,v,y,r,d,b,rfl⟩
  · exact a (by omega) le_rfl sp st tx (by omega) (by omega) hw hS hu pow
  exact c (by omega) le_rfl st tx (by omega) (by omega) hw hS hu pow u d y r b

set_option maxHeartbeats 1200000 in
structure First (P : Bad.Block) (g : ℕ → ℂ) (k : ℕ) (η : ℝ) : Prop where
  condition : ∃ w b f, 0 < w ∧ b ∈ units w ∧ (∀ i ∈ P.ks, w.Coprime i) ∧
    (↑(w*(4*P.K):ℕ):ℝ) ≤ (↑(2*P.U:ℕ):ℝ)^(1-η) ∧ strand (2*P.U) P.Z k f ∧
    agrees P g (restrictTo w b f)

set_option maxHeartbeats 1200000 in
theorem spread_bound (hg : Center.PrimitiveGRH) (A k : ℕ) (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ (P : Bad.Block) (g : ℕ → ℂ), N = 2*P.U →
    height N^(exponent A 2) ≤ P.Z → First P g k η →
      P.spread g ≤ 4*(N:ℝ)^2/Real.log N^A := by
  filter_upwards [strand_class hg A k he] with N a
  rintro P g rfl y ⟨w,b,f,hw,hb,x,t,d,i⟩
  exact (spread_fixed i x).trans (a hw (by have := P.kp;positivity) hb t y d)

end
end R124.Paper.Cut
end

-- R124Port.CutFamilies
section
namespace R124.Paper.Cut
open Finset Filter MeasureTheory Wedge Minor Major Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open Model
open scoped ArithmeticFunction.vonMangoldt
variable {N t s n d m j u k q Z M U S B A w b : ℕ} {v C L x ε η : ℝ}
variable {χ : DirichletCharacter ℂ q} {f g : ℕ → ℂ} {I J : Finset ℕ}
variable {z : ℂ} {u₀ : ℕ → ℝ}
variable {P : Bad.Block} {c : Bad.Coeff} {β : ℕ → ℕ → ℂ}
variable {a J₀ : ℕ}

set_option maxHeartbeats 1200000 in
theorem plain_eq (i : 2 ≤ n) (Z : ℕ) (f : ℕ → ℂ) (v : ℝ) :
    atom Z f ilWeight v n = tone v n * mask Z f n := by
  have r := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast (show 1 < n by omega))
  rw [atom,logMul,ilWeight,max_eq_right i,←mul_assoc (↑((Real.log n)⁻¹):ℂ),
    ←Complex.ofReal_mul,inv_mul_cancel₀ r.ne',Complex.ofReal_one,one_mul]

set_option maxHeartbeats 1200000 in
theorem ordinary (a : 1 ≤ s) (h : s ≤ t) (b : t ≤ N)
    (g : Data f z) (y : |v| ≤ (N:ℝ)^k) (Z : ℕ) :
    strand N Z k (part s t (fun n => tone v n * mask Z f n)) := by
  refine ⟨s,t,a,h,b,Or.inr ⟨f,z,ilWeight,v,g,inverse,y,?_,?_⟩⟩
  · intro n hn
    have d := (mem_Ioc.mp hn).1
    rw [plain_eq (by omega),norm_mul,tone_norm (by omega),one_mul]
    exact mask_bound Z g.cap _
  funext n
  unfold part
  split
  · rename_i p
    have d := (mem_Ioc.mp p).1
    exact (plain_eq (by omega) _ _ _).symm
  rfl

set_option maxHeartbeats 1200000 in
theorem ordinary_zero (a : 1 ≤ s) (h : s ≤ t) (b : t ≤ N)
    (g : Data f z) (Z k : ℕ) :
    strand N Z k (part s t (mask Z f)) := by
  have r := ordinary a h b g (by simp : |(0:ℝ)| ≤ (N:ℝ)^k) Z
  simpa only [tone,Twist.iv,Complex.ofReal_zero,zero_mul,mul_zero,Complex.cpow_zero,one_mul]
    using r

set_option maxHeartbeats 1200000 in
theorem logarithm (a : 1 ≤ s) (h : s ≤ t) (b : t ≤ N)
    (g : Data f z) (y : |v| ≤ (N:ℝ)^k) (l : 1 ≤ Real.log N) (Z : ℕ) :
    strand N Z k (part s t (fun n => tone v n *
      (((Real.log n:ℂ) / (Real.log N:ℂ)) * mask Z f n))) := by
  have p := zero_lt_one.trans_le l
  have m : (Real.log N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ l
  have r (n : ℕ) : atom Z f (fun _ => (Real.log N)⁻¹) v n =
      tone v n * (((Real.log n:ℂ)/(Real.log N:ℂ))*mask Z f n) := by
    rw [atom,logMul,Complex.ofReal_inv];ring
  refine ⟨s,t,a,h,b,Or.inr ⟨f,z,(fun _ => (Real.log N)⁻¹),v,g,
    constant (by positivity) (by linarith),y,?_,?_⟩⟩
  · intro n hn
    have i := mem_Ioc.mp hn
    have d : 0 < n := by omega
    have e := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast d)
    rw [r,norm_mul,tone_norm d,one_mul,norm_mul,norm_div,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg e,abs_of_pos p]
    refine (mul_le_of_le_one_right (by positivity) (mask_bound Z g.cap n)).trans ?_
    exact (div_le_one p).mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr (i.2.trans b)))
  simp only [funext r]

set_option maxHeartbeats 1200000 in
theorem primes (a : 1 ≤ s) (h : s ≤ t) (b : t ≤ N) (Z k : ℕ) :
    strand N Z k (primeCut s t) := ⟨s,t,a,h,b,Or.inl rfl⟩

end
end R124.Paper.Cut
end

-- R124Port.CutSaving
section
namespace R124.Paper.Cut
open Finset Filter MeasureTheory Wedge Minor Major Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open Model
open scoped ArithmeticFunction.vonMangoldt
variable {N t s n d m j u k q Z M U S B A w b : ℕ} {v C L x ε η : ℝ}
variable {χ : DirichletCharacter ℂ q} {f g : ℕ → ℂ} {I J : Finset ℕ}
variable {z : ℂ} {u₀ : ℕ → ℝ}
variable {P : Bad.Block} {c : Bad.Coeff} {β : ℕ → ℕ → ℂ}
variable {a J₀ : ℕ}

set_option maxHeartbeats 1200000 in
def req (a J : ℕ) := exponent (4*a+2) 2 + 399 + 4*a + 2*J

set_option maxHeartbeats 1200000 in
theorem log_scale (p : 0 < x) (b : x ≤ (N:ℝ)^B)
    (h : (B:ℝ) ≤ Real.log N) :
    Real.log x ≤ Real.log N^2 := by
  refine (Real.log_le_log p b).trans ?_
  rw [Real.log_pow,pow_two]
  exact mul_le_mul_of_nonneg_right h ((Nat.cast_nonneg _).trans h)

set_option maxHeartbeats 1200000 in
theorem spread_price (l : 4 ≤ Real.log N) (i : 1 ≤ Real.log x)
    (g : Real.log x ≤ Real.log N^2) (d : N = 2*U) (a : ℕ) :
    4*(N:ℝ)^2/Real.log N^(4*a+2) ≤ ((U:ℝ)/Real.log x^a)^2 := by
  have u := zero_lt_one.trans_le i
  have v : 0 < Real.log N := by linarith
  have z : (N:ℝ) = 2*U := by exact_mod_cast d
  have e : (Real.log x^a)^2 * 16 ≤ Real.log N^(4*a+2) := by
    rw [pow_add]
    apply mul_le_mul _ (show 16 ≤ Real.log N^2 by nlinarith) (by norm_num) (by positivity)
    refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ u.le g a) 2).trans_eq ?_
    rw [←pow_mul,←pow_mul,show 2*(a*2) = 4*a by omega]
  nth_rw 1 [z]
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (U:ℝ))]

set_option maxHeartbeats 1200000 in
theorem cover_price (l : 4 ≤ Real.log N) (i : 1 ≤ Real.log x) (p : 0 < x)
    (g : Real.log x ≤ Real.log N^2) (d : Bad.Shaped P x L)
    (j : (P.Y:ℝ) ≤ x * Real.log x^J₀)
    (z : height N^(req a J₀) ≤ P.Z) :
    (P.Y:ℝ)*ht P.Y^133*(Real.log x^a)^2 ≤ x * P.Z := by
  have w := zero_lt_one.trans_le i
  have r : 0 < Real.log N := by linarith
  have o : 1 ≤ (height N:ℝ) := by exact_mod_cast (height_bound (by linarith : 2 ≤ Real.log N)).1
  have h := (height_bound (show 2 ≤ Real.log N by linarith)).2.2
  have b : Real.log x ≤ (height N:ℝ)^2 := g.trans (pow_le_pow_left₀ r.le h _)
  have u : ht P.Y ≤ (height N:ℝ)^3 := by
    have q : 0 < (P.Y:ℝ) := p.trans_le (d.eq.le.trans P.xy)
    have v := Real.log_le_log q (Bad.y_bound d)
    rw [Real.log_pow] at v
    have e : 4 ≤ (height N:ℝ) := l.trans h
    unfold ht
    push_cast at v
    nlinarith only [v,b,i,mul_le_mul_of_nonneg_right e (sq_nonneg (height N:ℝ))]
  have hh := zero_le_one.trans (ht_ge P.Y)
  have f : (P.Y:ℝ) ≤ x*((height N:ℝ)^2)^J₀ := j.trans (by gcongr)
  calc
    _ ≤ x*((height N:ℝ)^2)^J₀*((height N:ℝ)^3)^133*(((height N:ℝ)^2)^a)^2 :=
      mul_le_mul (mul_le_mul f (pow_le_pow_left₀ (zero_le_one.trans (ht_ge _)) u _)
        (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ w.le b a) 2)
        (by positivity) (by positivity)
    _ ≤ x * P.Z := by
      rw [mul_assoc,mul_assoc,←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (Nat.cast_le.mpr z)) p.le
      rw [Nat.cast_pow]
      exact pow_le_pow_right₀ o (by unfold req;omega)

end
end R124.Paper.Cut
end

-- R124Port.CutResult
section
namespace R124.Paper.Cut
open Finset Filter MeasureTheory Wedge Minor Major Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open Model
open scoped ArithmeticFunction.vonMangoldt
variable {N t s n d m j u k q Z M U S B A w b : ℕ} {v C L x ε η : ℝ}
variable {χ : DirichletCharacter ℂ q} {f g : ℕ → ℂ} {I J : Finset ℕ}
variable {z : ℂ} {u₀ : ℕ → ℝ}
variable {P : Bad.Block} {c : Bad.Coeff} {β : ℕ → ℕ → ℂ}
variable {a J₀ : ℕ}

set_option maxHeartbeats 1200000 in
theorem transfer_event {P : ℕ → Prop} (h : ∀ᶠ N : ℕ in atTop, P N) (B : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ N : ℕ, x ≤ (N:ℝ)^B → P N := by
  obtain ⟨i,v⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop ((i:ℝ)^B)] with x y
  intro N z
  apply v
  by_contra w
  have u : (N:ℝ) ≤ i := Nat.cast_le.mpr (le_of_not_ge w)
  exact y.not_ge (z.trans (pow_le_pow_left₀ (by positivity) u _))

set_option maxHeartbeats 1200000 in
theorem bilinear (hg : Center.PrimitiveGRH) (hs : Spectral.Input)
    (e : 0 < ε) (e' : ε ≤ 1) (v : 0 < η) (a B J k : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ P : Bad.Block, P.a ≠ 0 →
    Bad.Shaped P x (x^ε) → (P.Z:ℝ)^2 ≤ x^ε →
    x ≤ (↑(2*P.U:ℕ):ℝ)^B → (P.Y:ℝ) ≤ x * Real.log x^J →
    height (2*P.U)^(req a J) ≤ P.Z →
    ∀ c : Bad.Coeff, First P c.base k η → ∀ β, Bad.Bounded β →
      ‖Bad.actual P c β‖ ≤ 2042*x/(Real.log x)^a := by
  have lt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Bad.savings hs e e',transfer_event (spread_bound hg (4*a+2) k v) B,
    transfer_event (lt.eventually_ge_atTop 4) B,transfer_event (lt.eventually_ge_atTop (B:ℝ)) B,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop 0] with x u f w l i p
  intro P p₀ q z d j b c g β h
  have r : 4 ≤ Real.log (↑(2*P.U:ℕ):ℝ) := w _ d
  have y : (B:ℝ) ≤ Real.log (↑(2*P.U:ℕ):ℝ) := l _ d
  have price₀ := log_scale p d y
  have h₀ := (height_bound (by linarith : 2 ≤ Real.log (↑(2*P.U:ℕ):ℝ))).1
  have b' : height (2*P.U)^(exponent (4*a+2) 2) ≤ P.Z :=
    (Nat.pow_le_pow_right h₀ (show exponent (4*a+2) 2 ≤ req a J by unfold req;omega)).trans b
  have v' := f _ d P _ rfl b' g
  exact u P p₀ q z c β h _ (one_le_pow₀ i)
    (cover_price r i p price₀ q j b) (v'.trans (spread_price r i price₀ rfl a))

end
end R124.Paper.Cut
end

-- R124Port.BoxWeil
section
namespace R124.Paper.Box
open Finset Filter MeasureTheory Conjectures.SieveParity.KloostermanGeneralWeilBound_aux
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {q : ℕ} [NeZero q] {j k v : ZMod q} {a b u : (ZMod q)ˣ} {l m n : ℕ} {A B : ℤ}

set_option maxHeartbeats 950000 in
def K (j k : ZMod q) (a : (ZMod q)ˣ) :=
  ∑ x : (ZMod q)ˣ, ZMod.stdAddChar (j*x.val + k*(a*x⁻¹).val)

set_option maxHeartbeats 950000 in
theorem K_norm (j k : ZMod q) (a : (ZMod q)ˣ) :
    ‖K j k a‖ ≤ (#q.divisors:ℝ) * Real.sqrt q * (q.gcd j.val : ℝ) := by
  let h := k * a.val
  have he : K j k a =
      ∑ x : (ZMod q)ˣ,
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) *
          (((j.val * (x : ZMod q).val + h.val * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℂ) /
            (q : ℂ))) := by
    refine sum_congr rfl fun x _ => ?_
    let n := j.val * (x : ZMod q).val + h.val * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val
    have e : j*x.val + k*(a*x⁻¹).val = ((n:ℤ) : ZMod q) := by
      dsimp only [n]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,← mul_assoc]
    rw [e,ZMod.stdAddChar_coe]
    dsimp only [n]
    push_cast
    rw [mul_div_assoc]
  have b := Conjectures.SieveParity.KloostermanGeneralWeilBound q j.val h.val (NeZero.pos q)
  dsimp only at b
  rw [dite_eq_right (NeZero.ne q)] at b
  rw [he]
  refine b.trans ?_
  have d : (j.val.gcd h.val).gcd q ∣ q.gcd j.val :=
    Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
      ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
  have p : 0 < q.gcd j.val := Nat.gcd_pos_of_pos_left _ (NeZero.pos q)
  have i : ((j.val.gcd h.val).gcd q:ℝ) ≤ (q.gcd j.val : ℝ) := by
    exact_mod_cast Nat.le_of_dvd p d
  rw [Real.sqrt_mul' _ (Nat.cast_nonneg q),mul_assoc,mul_comm (Real.sqrt q)]
  have hi : (1:ℝ) ≤ q.gcd j.val := by exact_mod_cast p
  gcongr
  exact (Real.sqrt_le_sqrt i).trans (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)

set_option maxHeartbeats 950000 in
def dual (q : ℕ) [NeZero q] (A : ℤ) (l : ℕ) (j : ZMod q) :=
  if j = 0 then (0:ℂ) else intervalFourier q A l j

set_option maxHeartbeats 950000 in
theorem half_harmonic (q : ℕ) :
    ∑ j ∈ Ico 1 q, (q.gcd j:ℝ) * (j:ℝ)⁻¹ ≤
      (#q.divisors:ℝ) * (1+Real.log q) := by
  let e (j : ℕ) := (q.gcd j, j / q.gcd j)
  have ret (j : ℕ) : (e j).1 * (e j).2 = j := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have inj : Function.Injective e :=
    fun i j h => by simpa only [ret] using congrArg (fun z : ℕ × ℕ => z.1*z.2) h
  refine (sum_le_sum_of_injOn (g:= fun z : ℕ × ℕ => (z.2:ℝ)⁻¹)
    (t:=q.divisors ×ˢ box q) e inj.injOn ?_ ?_ (fun _ _ _ => by positivity)).trans ?_
  · rintro _ hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have ⟨u,v⟩ := mem_Ico.mp hi
    have hq : 0 < q := by omega
    have p := Nat.gcd_pos_of_pos_left i hq
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hq.ne'⟩,
      mem_Icc.mpr ⟨?_,(Nat.div_le_self _ _).trans v.le⟩⟩
    exact Nat.div_pos (Nat.gcd_le_right q u) p
  · intro i hi
    have gp : 0 < q.gcd i := Nat.gcd_pos_of_pos_right _ (mem_Ico.mp hi).1
    have h : ((e i).1:ℝ)*((e i).2:ℝ) = (i:ℝ) := by exact_mod_cast ret i
    have d : (0:ℝ) < (e i).1 := by exact_mod_cast gp
    change ((e i).1:ℝ) * (i:ℝ)⁻¹ ≤ ((e i).2:ℝ)⁻¹
    rw [← h,mul_inv,←mul_assoc,mul_inv_cancel₀ d.ne',one_mul]
  · simp only [sum_product,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (TypeOne.harmonic q) (Nat.cast_nonneg _)

set_option maxHeartbeats 950000 in
def cap (q : ℕ) := (2:ℝ)*q*#q.divisors*(1+Real.log q)

set_option maxHeartbeats 950000 in
theorem sum_dual_gcd (A : ℤ) (l : ℕ) :
    ∑ j : ZMod q, ‖dual q A l j‖ * (q.gcd j.val : ℝ) ≤ cap q := by
  have expand (f : ZMod q → ℝ) :
      ∑ j : ZMod q, f j = ∑ i ∈ range q, f (i:ZMod q) := by
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl (fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm)
  rw [expand, sum_range_eq_add_Ico _ (NeZero.pos q)]
  simp only [Nat.cast_zero, show dual q A l 0 = 0 by simp [dual],norm_zero,zero_mul,zero_add]
  let g (i : ℕ) := (q.gcd i:ℝ)*(i:ℝ)⁻¹
  calc
    _ ≤ ∑ i ∈ Ico 1 q, (q:ℝ)*(g i+g (q-i)) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨p,r⟩ := mem_Ico.mp hi
      have y : (i:ZMod q).val = i := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt r]
      have j : (i:ZMod q) ≠ 0 := ZMod.val_pos.mp (by rw [y];exact p)
      rw [dual,ite_eq_right j,y]
      refine (mul_le_mul_of_nonneg_right
        (intervalFourier_norm_le_reciprocals A l i p r) (Nat.cast_nonneg _)).trans ?_
      dsimp only [g]
      rw [Nat.gcd_self_sub_right r.le]
      exact le_of_eq (by ring)
    _ = (2:ℝ)*q*∑ i ∈ Ico 1 q, g i := by
      rw [← mul_sum,sum_add_distrib,sum_Ico_reflect g 1 (m:=q) (n:=q) (by omega)]
      simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right]
      ring
    _ ≤ _ := by
      unfold cap
      rw [mul_assoc (2*(q:ℝ))]
      exact mul_le_mul_of_nonneg_left (half_harmonic q) (by positivity)

set_option maxHeartbeats 950000 in
theorem sum_dual (A : ℤ) (l : ℕ) :
    ∑ j : ZMod q, ‖dual q A l j‖ ≤ cap q := by
  refine le_trans (sum_le_sum fun i _ => ?_) (sum_dual_gcd (q:=q) A l)
  exact le_mul_of_one_le_right (norm_nonneg _) (by exact_mod_cast Nat.gcd_pos_of_pos_left i.val (NeZero.pos q))

end
end R124.Paper.Box
end

-- R124Port.BoxPair
section
namespace R124.Paper.Box
open Finset Filter MeasureTheory Conjectures.SieveParity.KloostermanGeneralWeilBound_aux
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {q : ℕ} [NeZero q] {j k v : ZMod q} {a b u : (ZMod q)ˣ} {l m n : ℕ} {A B : ℤ}

set_option maxHeartbeats 950000 in
def count (A : ℤ) (l : ℕ) (x : ZMod q) :=
  ∑ i ∈ range l, if (A : ZMod q) + i = -x then (1:ℂ) else 0

set_option maxHeartbeats 950000 in
theorem delta (t : ZMod q) : ∑ i : ZMod q, ZMod.stdAddChar (i*t) =
    if t = 0 then (q:ℂ) else 0 := by
  split_ifs with h
  · simp [h,ZMod.card]
  · simp_rw [mul_comm _ t]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

set_option maxHeartbeats 950000 in
theorem count_fourier (A : ℤ) (l : ℕ) (x : ZMod q) :
    (q:ℂ) * count A l x =
    ∑ j : ZMod q, intervalFourier q A l j * ZMod.stdAddChar (j*x) := by
  unfold intervalFourier count
  simp only [sum_mul,← AddChar.map_add_eq_mul,← mul_add,mul_sum]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun i _ => ?_
  simp only [delta,add_eq_zero_iff_eq_neg]
  split <;> simp

set_option maxHeartbeats 950000 in
def pair (A B : ℤ) (l m : ℕ) (a : (ZMod q)ˣ) :=
  ∑ x : (ZMod q)ˣ, count A l x.val * count B m (a*x⁻¹).val

set_option maxHeartbeats 950000 in
theorem pair_fourier (A B : ℤ) (l m : ℕ) (a : (ZMod q)ˣ) :
    (q:ℂ)^2 * pair A B l m a =
    ∑ j : ZMod q, ∑ k : ZMod q, intervalFourier q A l j * intervalFourier q B m k * K j k a := by
  unfold pair K
  rw [mul_sum]
  have e (x : (ZMod q)ˣ) :
      (q:ℂ)^2 * (count A l x.val * count B m (a*x⁻¹).val) =
        ((q:ℂ)*count A l x.val)*((q:ℂ)*count B m (a*x⁻¹).val) := by ring
  simp only [e,count_fourier,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun x _ => ?_
  rw [AddChar.map_add_eq_mul]
  ring

set_option maxHeartbeats 950000 in
theorem K_zero (k : ZMod q) (a : (ZMod q)ˣ) :
    K 0 k a = ∑ x : (ZMod q)ˣ, ZMod.stdAddChar (k*x.val) := by
  let e := (Equiv.inv (ZMod q)ˣ).trans (Equiv.mulLeft a)
  exact Fintype.sum_equiv e _ _ fun x => by simp [e]

set_option maxHeartbeats 950000 in
theorem K_diff (j k : ZMod q) (A B : ℤ) (l m : ℕ) (a b : (ZMod q)ˣ) :
    intervalFourier q A l j * intervalFourier q B m k * (K j k a - K j k b) =
      dual q A l j * dual q B m k * (K j k a - K j k b) := by
  by_cases i : j = 0
  · simp only [i,K_zero,sub_self,mul_zero]
  by_cases h : k = 0
  · simp [h,K]
  simp only [dual,ite_eq_right i,ite_eq_right h]

set_option maxHeartbeats 950000 in
theorem pair_diff (A B : ℤ) (l m : ℕ) (a b : (ZMod q)ˣ) :
    (q:ℂ)^2 * (pair A B l m a - pair A B l m b) =
    ∑ j : ZMod q, ∑ k : ZMod q, dual q A l j * dual q B m k * (K j k a - K j k b) := by
  rw [mul_sub,pair_fourier,pair_fourier,←sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [←sum_sub_distrib]
  exact sum_congr rfl fun k _ => by rw [← mul_sub,K_diff]

set_option maxHeartbeats 950000 in
def budget (q : ℕ) :=
  8 * Real.sqrt q * (#q.divisors:ℝ)^3 * (1+Real.log q)^2

set_option maxHeartbeats 950000 in
theorem pair_gap (A B : ℤ) (l m : ℕ) (a b : (ZMod q)ˣ) :
    ‖pair A B l m a - pair A B l m b‖ ≤ budget q := by
  have qp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ)^2 by positivity)
  rw [←Complex.norm_natCast q,←norm_pow,←norm_mul,pair_diff,norm_pow,Complex.norm_natCast]
  let c := 2 * (#q.divisors:ℝ) * Real.sqrt q
  have cn : 0 ≤ c := by unfold c;positivity
  calc
    _ ≤ ∑ j : ZMod q, ∑ k : ZMod q, c *
        (‖dual q A l j‖ * (q.gcd j.val:ℝ)) * ‖dual q B m k‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_))
      rw [norm_mul,norm_mul]
      refine (mul_le_mul_of_nonneg_left (le_trans (norm_sub_le _ _)
        (add_le_add (K_norm j k a) (K_norm j k b))) (by positivity)).trans ?_
      unfold c
      exact le_of_eq (by ring)
    _ = c * (∑ j : ZMod q, ‖dual q A l j‖ * (q.gcd j.val:ℝ)) *
        ∑ k : ZMod q, ‖dual q B m k‖ := by
      rw [mul_sum _ _ c, sum_mul]
      exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
    _ ≤ c * cap q * cap q := by
      have j := sum_dual_gcd (q:=q) A l
      have t : 0 ≤ cap q := (sum_nonneg (fun _ _ => by positivity)).trans j
      gcongr
      exact sum_dual _ _
    _ = _ := by unfold cap c budget; ring

end
end R124.Paper.Box
end

-- R124Port.BoxAverage
section
namespace R124.Paper.Box
open Finset Filter MeasureTheory Conjectures.SieveParity.KloostermanGeneralWeilBound_aux
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {q : ℕ} [NeZero q] {j k v : ZMod q} {a b u : (ZMod q)ˣ} {l m n : ℕ} {A B : ℤ}

set_option maxHeartbeats 950000 in
def hasProduct (a : (ZMod q)ˣ) (x y : ZMod q) : ℂ :=
  if x*y = a.val then 1 else 0

set_option maxHeartbeats 950000 in
theorem single (a : (ZMod q)ˣ) (x y : ZMod q) :
    ∑ u : (ZMod q)ˣ, (if x = -u.val then (1:ℂ) else 0) *
      (if y = -(a*u⁻¹).val then 1 else 0) = hasProduct a x y := by
  by_cases h : IsUnit (-x)
  · obtain ⟨u,hu⟩ := h
    have e (t : (ZMod q)ˣ) : x = -t.val ↔ t = u := by
      rw [Units.ext_iff,hu,eq_neg_iff_add_eq_zero,eq_neg_iff_add_eq_zero,add_comm]
    simp only [e,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,one_mul]
    have he : y = -(a*u⁻¹).val ↔ x*y = a.val := by
      rw [eq_neg_iff_add_eq_zero,← (u.isUnit.mul_right_inj (c:=(0:ZMod q)))]
      rw [mul_zero,mul_add,Units.val_mul,mul_left_comm u.val a.val,← Units.val_mul,mul_inv_cancel,Units.val_one,
          mul_one,hu,neg_mul,neg_add_eq_zero]
    simp only [he,hasProduct]
  · have n (t : (ZMod q)ˣ) : x ≠ -t.val :=
      fun w => h (by rw [w,neg_neg];exact t.isUnit)
    have z : x*y ≠ a.val := by
      intro w
      exact h (IsUnit.mul_iff.mp (w.symm ▸ a.isUnit)).1.neg
    simp [n,hasProduct,z]

set_option maxHeartbeats 950000 in
theorem pair_hits (A B : ℤ) (l m : ℕ) (a : (ZMod q)ˣ) :
    pair A B l m a =
      ∑ i ∈ range l, ∑ j ∈ range m, hasProduct a (A+i) (B+j) := by
  unfold pair count
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => single _ _ _

set_option maxHeartbeats 950000 in
theorem all_hits (x y : ZMod q) :
    ∑ a : (ZMod q)ˣ, hasProduct a x y =
    if IsUnit x ∧ IsUnit y then 1 else 0 := by
  simp only [← IsUnit.mul_iff]
  by_cases h : IsUnit (x*y)
  · rw [ite_eq_left h]
    obtain ⟨u,hu⟩ := h
    have r (a : (ZMod q)ˣ) : x*y = a.val ↔ u = a := by rw [Units.ext_iff,hu]
    simp [hasProduct,r]
  · have r (a : (ZMod q)ˣ) : x*y ≠ a.val := fun w => h (w.symm ▸ a.isUnit)
    simp [hasProduct,r,h]

set_option maxHeartbeats 950000 in
def residue (a : (ZMod q)ˣ) (x y : ZMod q) : ℂ :=
  hasProduct a x y - if IsUnit x ∧ IsUnit y then 1/(q.totient:ℂ) else 0

set_option maxHeartbeats 950000 in
theorem residue_identity (A B : ℤ) (l m : ℕ) (a : (ZMod q)ˣ) :
    (q.totient:ℂ) * (∑ i ∈ range l, ∑ j ∈ range m, residue a (A+i) (B+j)) =
      ∑ b : (ZMod q)ˣ, (pair A B l m a - pair A B l m b) := by
  have nt : (q.totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp only [pair_hits,←sum_sub_distrib,mul_sum]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_sub_distrib,sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul,
    all_hits,residue,mul_sub]
  split <;> field_simp
  ring

set_option maxHeartbeats 950000 in
theorem centered (A B : ℤ) (l m : ℕ) (a : (ZMod q)ˣ) :
    ‖∑ i ∈ range l, ∑ j ∈ range m, residue a (A+i) (B+j)‖ ≤ budget q := by
  have p : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  apply le_of_mul_le_mul_left _ p
  rw [←Complex.norm_natCast q.totient,←norm_mul,residue_identity,Complex.norm_natCast]
  apply le_trans (norm_sum_le _ _)
  simpa only [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) (fun b _ => pair_gap A B l m a b))

end
end R124.Paper.Box
end

-- R124Port.BoxResidue
section
namespace R124.Paper.Box
open Finset Filter MeasureTheory Conjectures.SieveParity.KloostermanGeneralWeilBound_aux
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {q : ℕ} [NeZero q] {l m n u v w t e r s d i j : ℕ} {a : ℤ}

omit [NeZero q] in
set_option maxHeartbeats 950000 in
theorem unit_cast (ha : a.natAbs.Coprime q) : IsUnit (a:ZMod q) := by
  have b := (ZMod.isUnit_iff_coprime _ _).mpr ha
  cases a with
  | ofNat n => simpa using b
  | negSucc n =>
    change IsUnit ((↑(n+1:ℕ)) : ZMod q) at b
    simpa only [Int.negSucc_eq,Int.cast_neg,Int.cast_natCast,Int.cast_add,Int.cast_one,Nat.cast_add,Nat.cast_one] using b.neg

set_option maxHeartbeats 950000 in
theorem convert_hit (a : ℤ) (q m n : ℕ) :
    (Spectral.hit n q a m) =
      if (m:ZMod q)*n = a then 1 else 0 := by
  have eq : (q:ℤ) ∣ (n:ℤ)*m - a ↔ (m:ZMod q)*n = a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero,mul_comm]
  simp only [Spectral.hit,eq]

set_option maxHeartbeats 950000 in
theorem convert_uniform (q m n : ℕ) :
    Bad.uniform q m n =
      if IsUnit ((m:ZMod q)*n) then 1/(q.totient:ℂ) else 0 := by
  simp only [Bad.uniform,IsUnit.mul_iff,ZMod.isUnit_iff_coprime]

set_option maxHeartbeats 950000 in
theorem scale (a : ℤ) (b z : (ZMod q)ˣ) (x y : ZMod q)
    (hz : (a:ZMod q) = z.val*b.val) (he : (m:ZMod q)*n = z.val*(x*y)) :
    Bad.discrepancy a q m n = residue b x y := by
  simp only [Bad.discrepancy,convert_hit,convert_uniform,he,hz,IsUnit.mul_iff,z.isUnit,
    true_and,z.isUnit.mul_right_inj,residue,hasProduct]

set_option maxHeartbeats 950000 in
def origin (z : (ZMod q)ˣ) (v : ℕ) : ℤ :=
  ((z⁻¹.val*(v:ZMod q)).val:ℕ)

set_option maxHeartbeats 950000 in
theorem linear (z : (ZMod q)ˣ) (h : z.val = (w:ZMod q)) (u i : ℕ) :
    (↑(u+w*i:ℕ) : ZMod q) = z.val * ((origin z u:ZMod q) + i) := by
  unfold origin
  push_cast
  rw [ZMod.natCast_zmod_val,mul_add,←mul_assoc,Units.mul_inv,one_mul,h]

set_option maxHeartbeats 950000 in
theorem progression (ha : a.natAbs.Coprime q) (hw : w.Coprime q) (ht : t.Coprime q)
    (u v l m : ℕ) :
    ‖∑ i ∈ range l, ∑ j ∈ range m, Bad.discrepancy a q (u+w*i) (v+t*j)‖ ≤ budget q := by
  obtain ⟨r,hr⟩ := (ZMod.isUnit_iff_coprime _ _).mpr hw
  obtain ⟨s,hs⟩ := (ZMod.isUnit_iff_coprime _ _).mpr ht
  obtain ⟨b,hb⟩ := unit_cast ha
  let z := r*s
  have hz : (a:ZMod q) = z.val*(z⁻¹*b).val := by
    rw [Units.val_mul (a:=z⁻¹),←mul_assoc,Units.mul_inv,one_mul,hb]
  refine le_trans (le_of_eq (congrArg norm ?_)) (centered (origin r u) (origin s v) l m (z⁻¹*b))
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => scale _ _ _ _ _ hz ?_
  rw [linear r hr u i,linear s hs v j]
  unfold z
  rw [Units.val_mul]
  ring

set_option maxHeartbeats 950000 in
theorem drop (ha : a.natAbs.Coprime q) (h : ¬e.Coprime q) (m n : ℕ) :
    Bad.discrepancy a q (e*m) n = 0 := by
  have b : ¬ IsUnit ((↑(e*m:ℕ):ZMod q)*n) := by
    simp only [Nat.cast_mul,IsUnit.mul_iff,ZMod.isUnit_iff_coprime,h,false_and,not_false_eq_true]
  have u : (↑(e*m:ℕ):ZMod q)*n ≠ a := fun y => b (y.symm ▸ unit_cast ha)
  rw [Bad.discrepancy,convert_hit,convert_uniform,ite_eq_right u,ite_eq_right b,sub_zero]

set_option maxHeartbeats 950000 in
theorem multiplier (ha : a.natAbs.Coprime q) (hw : w.Coprime q) (ht : t.Coprime q)
    (e u v l m : ℕ) :
    ‖∑ i ∈ range l, ∑ j ∈ range m, Bad.discrepancy a q (e*(u+w*i)) (v+t*j)‖ ≤ budget q := by
  by_cases b : e.Coprime q
  · simp only [mul_add e, ← mul_assoc e]
    exact progression ha (b.mul_left hw) ht _ _ _ _
  simp only [drop ha b,sum_const_zero,norm_zero]
  unfold budget;positivity

end
end R124.Paper.Box
end

-- R124Port.BoxWeight
section
namespace R124.Paper.Box
open Finset Filter MeasureTheory Conjectures.SieveParity.KloostermanGeneralWeilBound_aux
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {q : ℕ} [NeZero q] {l m n u v w t e r s d i j : ℕ} {a : ℤ}

set_option maxHeartbeats 950000 in
theorem up (f : ℕ → ℂ) (u : ℕ → ℝ) (p : ∀ n, 0 ≤ u n) (h : Monotone u)
    {t : ℕ} {B : ℝ} (a : ∀ j, j ≤ t → ‖∑ i ∈ range j, f i‖ ≤ B) :
    ‖∑ n ∈ range t, (u n:ℂ)*f n‖ ≤ 2*u t*B := by
  have bp := (norm_nonneg _).trans (a 0 (Nat.zero_le _))
  rw [Wedge.drop_last]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ (∑ n ∈ range t, (u (n+1)-u n)*B) + u t*B := by
      refine add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)) ?_
      · have z := sub_nonneg.mpr (h (show n ≤ n+1 by omega))
        rw [norm_mul,norm_sub_rev,← Complex.ofReal_sub,Complex.norm_real,
          Real.norm_eq_abs,abs_of_nonneg z]
        exact mul_le_mul_of_nonneg_left (a _ (mem_range.mp hn)) z
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p t)]
      exact mul_le_mul_of_nonneg_left (a _ le_rfl) (p t)
    _ ≤ _ := by
      rw [←sum_mul,sum_range_sub]
      linarith only [mul_nonneg (p 0) bp]

set_option maxHeartbeats 950000 in
def longSum (a : ℤ) (q e u v w t l m : ℕ) (g h : ℕ → ℝ) :=
  ∑ i ∈ range l, ∑ j ∈ range m, (g i:ℂ)*((h j:ℂ)*Bad.discrepancy a q (e*(u+w*i)) (v+t*j))

set_option maxHeartbeats 950000 in
theorem weighted (ha : a.natAbs.Coprime q) (hw : w.Coprime q) (ht : t.Coprime q)
    (e u v l m : ℕ) {g h : ℕ → ℝ} (gn : ∀ i, 0 ≤ g i) (hn : ∀ j, 0 ≤ h j)
    (gp : Monotone g) (hp : Monotone h) :
    ‖longSum a q e u v w t l m g h‖ ≤ 4 * g l * h m * budget q := by
  unfold longSum
  simp only [← mul_sum]
  rw [show 4 * g l * h m * budget q = 2*g l*(2*h m*budget q) by ring]
  refine up _ g gn gp fun l' _ => ?_
  rw [sum_comm]
  simp only [←mul_sum]
  refine up _ h hn hp fun m' _ => ?_
  rw [sum_comm]
  exact multiplier ha hw ht _ _ _ _ _

set_option maxHeartbeats 950000 in
theorem budget_nn (q : ℕ) : 0 ≤ budget q := by unfold budget;positivity

open Dispersion

set_option maxHeartbeats 950000 in
theorem sum_budget (Q d : ℕ) :
    ∑ q ∈ box Q, (Bad.tau q)^d * budget q ≤
      8 * Real.sqrt Q * Q * (ht Q)^(2^(d+3)+2) := by
  have hp : 0 ≤ ht Q := zero_le_one.trans (ht_ge Q)
  calc
    _ ≤ ∑ q ∈ box Q, 8 * Real.sqrt Q * (ht Q)^2 * (Bad.tau q)^(d+3) := by
      refine sum_le_sum fun q hq => ?_
      have ⟨p,b⟩ := mem_Icc.mp hq
      have lg : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast p)
      have ll : (1+Real.log q) ≤ ht Q := by
        unfold ht
        have q₀ : 0 < q := p
        exact add_le_add le_rfl (Real.log_le_log (by positivity) (by exact_mod_cast b))
      unfold budget Bad.tau
      rw [pow_add]
      calc
        _ = 8*Real.sqrt q*(1+Real.log q)^2*((#q.divisors:ℝ)^d*(#q.divisors:ℝ)^3) := by ring
        _ ≤ _ := by gcongr
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (Bad.moment Q (d+3)) (by positivity)).trans ?_
      rw [pow_add _ (2^(d+3))]
      exact le_of_eq (by ring)

end
end R124.Paper.Box
end

-- R124Port.BoxAll
section
namespace R124.Paper.Box
open Finset Filter MeasureTheory Conjectures.SieveParity.KloostermanGeneralWeilBound_aux
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {q : ℕ} {l m n u v w t e r s d i j : ℕ} {a : ℤ}

open Dispersion

set_option maxHeartbeats 950000 in
theorem log_pay (A d : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ, 0 < Q → (Q:ℝ) ≤ (X:ℝ)^(3/5:ℝ) →
      4 * (X:ℝ)^(1/20:ℝ) * (∑ q ∈ box Q, Bad.tau q^d * budget q) ≤
        X / Real.log X^A := by
  let k := 2^(d+3)+2
  have lt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lt.eventually_ge_atTop 2,eventually_ge_atTop 1,
    logSaving (k+A) (show (0:ℝ)<1/20 by norm_num)
      (show (0:ℝ)<32*2^k by positivity)] with X hl hx s
  change 2 ≤ Real.log X at hl
  have xp : (1:ℝ) ≤ X := by exact_mod_cast hx
  have xt : (0:ℝ) < X := by linarith
  have g : 0 < Real.log X := by linarith
  intro Q qp w
  have pq : 0 ≤ ht Q := zero_le_one.trans (ht_ge Q)
  have qx : ht Q ≤ 2*Real.log X := by
    have r : (Q:ℝ) ≤ X := w.trans (Real.rpow_le_self_of_one_le xp (by norm_num))
    have r' := Real.log_le_log (by positivity) r
    unfold ht
    linarith
  rw [le_div_iff₀ (by positivity)]
  have sq : Real.sqrt Q ≤ (X:ℝ)^(3/10:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) w (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
    rw [←Real.rpow_mul xt.le];norm_num
  calc
    _ ≤ 4 * (X:ℝ)^(1/20:ℝ) * (8*Real.sqrt Q*Q*(ht Q)^k)*Real.log X^A := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_budget Q d)
        (by positivity)) (by positivity)
    _ ≤ 4 * (X:ℝ)^(1/20:ℝ) * (8*(X:ℝ)^(3/10:ℝ)*(X:ℝ)^(3/5:ℝ)*
        (2*Real.log X)^k)*Real.log X^A := by gcongr
    _ = (X:ℝ)^(19/20:ℝ)*(32*2^k*Real.log X^(k+A)) := by
      rw [show (19/20:ℝ) = 1/20+(3/10+3/5) by norm_num,
        Real.rpow_add xt,Real.rpow_add xt,pow_add (Real.log X),mul_pow (2:ℝ)];ring
    _ ≤ (X:ℝ)^(19/20:ℝ)*(X:ℝ)^(1/20:ℝ) := by gcongr
    _ = _ := by rw [←Real.rpow_add xt,show (19/20:ℝ)+1/20=1 by norm_num,Real.rpow_one]

set_option maxHeartbeats 950000 in
def priced (a : ℤ) (q : ℕ) (value : ℂ) (cost : ℝ) :=
  0 ≤ cost ∧ (value = 0 ∨ ∃ (e u v w t l m : ℕ) (g h : ℕ → ℝ) (c : ℂ),
      w.Coprime q ∧ t.Coprime q ∧ (∀ i, 0 ≤ g i) ∧ (∀ j, 0 ≤ h j) ∧
      Monotone g ∧ Monotone h ∧ ‖c‖*g l*h m ≤ cost ∧
      value = c * longSum a q e u v w t l m g h)

set_option maxHeartbeats 950000 in
theorem price {value : ℂ} {cost : ℝ} (hq : 0 < q) (ha : a.natAbs.Coprime q)
    (b : priced a q value cost) : ‖value‖ ≤ 4*cost*budget q := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨p, e | ⟨e,u,v,w,t,l,m,g,h,c,hw,ht',gn,hn,gp,hp,cv,rfl⟩⟩ := b
  · rw [e,norm_zero];exact mul_nonneg (by positivity) (budget_nn _)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (weighted ha hw ht' e u v l m gn hn gp hp)
    (norm_nonneg c)).trans ?_
  rw [show ‖c‖*(4*g l*h m*budget q) = 4*(‖c‖*g l*h m)*budget q by ring]
  exact mul_le_mul_of_nonneg_right (by gcongr) (budget_nn _)

set_option maxHeartbeats 950000 in
theorem long_factors {ι : Type*} (A d : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ, 0 < Q → (Q:ℝ) ≤ (X:ℝ)^(3/5:ℝ) →
    ∀ (a : ℤ) (I : ℕ → Finset ι) (v : ℕ → ι → ℂ) (c : ℕ → ι → ℝ),
      (∀ q ∈ box Q, ∀ i ∈ I q, a.natAbs.Coprime q ∧ priced a q (v q i) (c q i)) →
      (∀ q ∈ box Q, ∑ i ∈ I q, c q i ≤ (X:ℝ)^(1/20:ℝ)*Bad.tau q^d) →
    ∑ q ∈ box Q, ∑ i ∈ I q, ‖v q i‖ ≤ X / Real.log X^A := by
  filter_upwards [log_pay A d] with X z
  intro Q p w a I v c h b
  refine le_trans ?_ (z Q p w)
  rw [mul_sum]
  refine sum_le_sum fun q y => ?_
  calc
    _ ≤ ∑ i ∈ I q, 4*c q i*budget q := sum_le_sum (fun i u =>
      price (mem_Icc.mp y).1 (h q y i u).1 (h q y i u).2)
    _ = 4*(∑ i ∈ I q, c q i)*budget q := by rw [mul_sum,sum_mul]
    _ ≤ 4*((X:ℝ)^(1/20:ℝ)*Bad.tau q^d)*budget q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b q y) (by norm_num)) (budget_nn q)
    _ = _ := by ring

end
end R124.Paper.Box
end

-- R124Port.MovingBridge
section
namespace R124.Paper.Moving
open Finset Filter MeasureTheory Goldbach.Dyadic2k.HighModulus Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {q A d S X Q w b N H R M Z r m n t k : ℕ} {f g : ℕ → ℂ} {x y η : ℝ}
variable {I J : Finset ℕ}

set_option maxHeartbeats 950000 in
theorem sum_units [NeZero q] {D : Type} [AddCommMonoid D] (f : ℕ → D) :
    ∑ u : (ZMod q)ˣ, f (u.val.val) = ∑ c ∈ units q, f c := by
  apply sum_bij (fun u _ => u.val.val)
  · exact fun u _ => unit_mem.mpr ⟨u.val.val_lt,ZMod.val_coe_unit_coprime u⟩
  · exact fun u _ v _ h => Units.ext (ZMod.val_injective q h)
  · intro i hi
    obtain ⟨h,g⟩ := unit_mem.mp hi
    exact ⟨ZMod.unitOfCoprime i g,mem_univ _,by
      rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast,Nat.mod_eq_of_lt h]⟩
  · exact fun _ _ => rfl

set_option maxHeartbeats 950000 in
theorem mass_eq [NeZero q] (I : Finset ℕ) (f : ℕ → ℂ) (u : (ZMod q)ˣ) :
    ablUnitClassMass I f u = row I f q u.val.val := by
  refine sum_congr rfl fun n _ => ?_
  have h : (n:ZMod q) = u.val ↔ n % q=u.val.val := by
    rw [←(ZMod.val_injective q).eq_iff, ZMod.val_natCast]
  simp only [h]

set_option maxHeartbeats 950000 in
theorem var_eq (p : 0 < q) (I : Finset ℕ) (f : ℕ → ℂ) :
    hbClassVar q I f = variance I f q := by
  have : NeZero q := ⟨p.ne'⟩
  have a : ablClassMean (ablUnitClassMass (s:=q) I f) = mean I f q := by
    simp only [ablClassMean,mass_eq]
    rw [sum_units (row I f q)]
    simpa only [unit_card] using row_mean I f p
  rw [hbClassVar,dite_eq_left p]
  simp only [ablClassVariance,a,mass_eq]
  exact sum_units (fun c => ‖row I f q c-mean I f q‖^2)

end
end R124.Paper.Moving
end

-- R124Port.MovingLoss
section
namespace R124.Paper.Moving
open Finset Filter MeasureTheory Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {q A d S X Q w b N H R M Z r m n t k : ℕ} {f g : ℕ → ℂ} {x y η : ℝ}
variable {I J : Finset ℕ}

set_option maxHeartbeats 950000 in
theorem cost_row (h : ∀ n ∈ I, n ≤ 2*N) (p : 0 < Q) (g : Q ≤ q) (e : Q ≤ N)
    (cap : ∀ n ∈ I, ‖f n‖ ≤ 1) (u : ℕ) :
    ‖row I f q u‖^2 ≤ 3*(N:ℝ)/Q * ∑ i ∈ I, if i % q = u then ‖f i‖ else 0 := by
  let J := {n ∈ I | n % q = u}
  have b : (#J:ℝ) ≤ 3*N/Q := Bad.Block.close_count
    (fun i hi => h i (mem_filter.mp hi).1)
    (k:=q) (fun i hi j hj => show i % q=j % q from
      (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) p g e
  rw [row,← sum_filter,← sum_filter]
  have r : (∑ n ∈ J, ‖f n‖) ≤ (#J:ℝ) := by
    simpa using (sum_le_card_nsmul J _ 1 fun n hn => cap n (mem_filter.mp hn).1)
  rw [sq]
  exact mul_le_mul ((norm_sum_le _ _).trans (r.trans b)) (norm_sum_le _ _)
    (norm_nonneg _) (by positivity)

set_option maxHeartbeats 950000 in
theorem cost_var (h : ∀ n ∈ I, n ≤ 2*N) (p : 0 < Q) (g : Q ≤ q) (e : Q ≤ N)
    (cap : ∀ n ∈ I, ‖f n‖ ≤ 1) :
    (∑ u ∈ units q, ‖row I f q u‖^2) ≤ 3*(N:ℝ)/Q * ∑ n ∈ I, ‖f n‖ := by
  refine le_trans (sum_le_sum fun u _ => cost_row h p g e cap u) ?_
  rw [← mul_sum,sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => ?_) (by positivity)
  rw [sum_ite_eq]
  split <;> simp

set_option maxHeartbeats 950000 in
theorem near_var (h : ∀ n ∈ I, n ≤ 2*N) (p : 0 < Q) (b : Q ≤ q) (e : Q ≤ N)
    (cap : ∀ n ∈ I, ‖g n - f n‖ ≤ 1) :
    variance I g q ≤ 2*variance I f q + 2*(3*(N:ℝ)/Q * ∑ n ∈ I, ‖g n - f n‖) := by
  let d := fun n => g n-f n
  have j := cost_var (f:=d) h p b e cap
  have u := complex_min (units q) (row I g q) (mean I f q)
  rw [row_mean _ _ (p.trans_le b)] at u
  refine u.trans (le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left j (by norm_num : (0:ℝ) ≤ 2))))
  rw [variance,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have r : row I g q i - mean I f q = (row I f q i - mean I f q) + row I d q i := by
    have t : row I d q i = row I g q i - row I f q i := by
      unfold row
      rw [←sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      unfold d
      split <;> simp
    rw [t];ring
  rw [r]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖row I f q i - mean I f q‖ - ‖row I d q i‖)]

set_option maxHeartbeats 950000 in
theorem loss_band (h : ∀ n ∈ I, n ≤ 2*N) (p : 0 < Q) (e : Q ≤ N)
    (band : J ⊆ Ico Q (2*Q)) (cap : ∀ n ∈ I, ‖g n - f n‖ ≤ 1) :
    ∑ q ∈ J, variance I g q ≤
      2*(∑ q ∈ J, variance I f q) + 6*N * ∑ n ∈ I, ‖g n - f n‖ := by
  have b : #J ≤ Q := (card_le_card band).trans (by rw [Nat.card_Ico];omega)
  refine (sum_le_sum fun q hq => near_var h p (mem_Ico.mp (band hq)).1 e cap).trans ?_
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b) (by positivity)).trans_eq ?_
  field_simp
  ring

set_option maxHeartbeats 950000 in
def gated (r : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ := if n.Coprime r then f n else 0

set_option maxHeartbeats 950000 in
def Supp (I : Finset ℕ) (f : ℕ → ℂ) (Z : ℕ) :=
  ∀ n ∈ I, f n ≠ 0 → ∀ p, p.Prime → p ∣ n → Z < p

set_option maxHeartbeats 950000 in
theorem remove (h : ∀ n ∈ I, 0 < n ∧ n ≤ X) (p : 0 < r) (z : 0 < Z)
    (c : ∀ n ∈ I, ‖f n‖ ≤ 1) (b : Supp I f Z) :
    ∑ n ∈ I, ‖gated r f n - f n‖ ≤ (#r.primeFactors:ℝ)*X/Z := by
  let J := {n ∈ I | f n ≠ 0 ∧ ¬n.Coprime r}
  have su : J ⊆ r.primeFactors.biUnion (fun q => {n ∈ J | q ∣ n}) := by
    intro n hn
    obtain ⟨q,v,s,y⟩ := Nat.Prime.not_coprime_iff_dvd.mp (mem_filter.mp hn).2.2
    exact mem_biUnion.mpr ⟨q,Nat.mem_primeFactors.mpr ⟨v,y,p.ne'⟩,mem_filter.mpr ⟨hn,s⟩⟩
  have l (q : ℕ) (hq : q ∈ r.primeFactors) :
      (#{n ∈ J | q ∣ n}:ℝ) ≤ X / (Z:ℝ) := by
    obtain ⟨hp,_,_⟩ := Nat.mem_primeFactors.mp hq
    by_cases w : Z < q
    · exact (Bad.multiples (I:=J) (fun i hi => h i (mem_filter.mp hi).1) q hp.pos).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (Nat.cast_le.mpr w.le))
    have y : {n ∈ J | q ∣ n} = ∅ := by
      ext n
      simp only [mem_filter,J,notMem_empty,iff_false]
      exact fun t => w (b n t.1.1 t.1.2.1 q hp t.2)
    rw [y,card_empty,Nat.cast_zero]
    positivity
  have k : ∑ n ∈ I, ‖gated r f n - f n‖ ≤ ∑ n ∈ J, (1:ℝ) := by
    unfold J
    rw [sum_filter]
    refine sum_le_sum fun n hn => ?_
    by_cases y : n.Coprime r
    · rw [gated,ite_eq_left y,sub_self,norm_zero,ite_eq_right (fun k => k.2 y)]
    by_cases t : f n = 0
    · simp [gated,y,t]
    simpa [gated,y,t] using c n hn
  rw [sum_const,nsmul_eq_mul,mul_one] at k
  refine k.trans ((Nat.cast_le.mpr ((card_le_card su).trans card_biUnion_le)).trans ?_)
  rw [Nat.cast_sum]
  simpa only [nsmul_eq_mul,mul_div_assoc] using sum_le_card_nsmul _ _ _ l

end
end R124.Paper.Moving
end

-- R124Port.MovingMasked
section
namespace R124.Paper.Moving
open Finset Filter MeasureTheory Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {q A d S X Q w b N H R M Z r m n t k : ℕ} {f g : ℕ → ℂ} {x y η : ℝ}
variable {I J : Finset ℕ}

set_option maxHeartbeats 950000 in
theorem band_sum (h : 0 < Q) (band : J ⊆ Ico Q (2*Q)) (co : ∀ q ∈ J, w.Coprime q)
    (I : Finset ℕ) (f : ℕ → ℂ) (b : ℕ) :
    (∑ q ∈ J, variance I (restrictTo w b f) q) ≤
      fixedClass I f w b 2 (2*Q) := by
  have y : J ⊆ {q ∈ Icc 1 (2*Q) | w.Coprime q} := by
    intro q hq
    obtain ⟨e,r⟩ := mem_Ico.mp (band hq)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.trans_le e,r.le⟩,co q hq⟩
  unfold fixedClass
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg y fun _ _ _ =>
    mul_nonneg (sq_nonneg _) (var_nonneg _ _ _))
  refine sum_le_sum fun q hq => ?_
  have v := h.trans_le (mem_Ico.mp (band hq)).1
  have pos : 1 ≤ #q.divisors := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr v.ne'⟩
  exact le_mul_of_one_le_left (var_nonneg _ _ _) (one_le_pow₀ (by exact_mod_cast pos))

set_option maxHeartbeats 950000 in
theorem masker (X : ℕ) (r : ℕ) (f : ℕ → ℂ) (a : ∀ n ∈ Cut.bulk X, ‖f n‖ ≤ 1)
    (p : 0 < r) (z : 0 < Z) (s : Supp (Cut.bulk X) f Z) :
    ∑ i ∈ Cut.bulk X, ‖gated r f i - f i‖ ≤ (#r.primeFactors:ℝ)*X/Z := by
  apply remove _ p z a s
  intro n g
  obtain ⟨l,e⟩ := mem_Ico.mp g
  omega

set_option maxHeartbeats 950000 in
theorem masked_band (p : 0 < Q) (qn : Q ≤ N) (band : J ⊆ Ico Q (2*Q))
    (co : ∀ q ∈ J, w.Coprime q) (pr : 0 < r) (z : 0 < Z)
    (cap : ∀ n ∈ Cut.bulk (2*N), ‖f n‖ ≤ 1)
    (s : Supp (Cut.bulk (2*N)) f Z) (b : ℕ) :
    (∑ q ∈ J, variance (Cut.bulk (2*N)) (gated r (restrictTo w b f)) q) ≤
      2*fixedClass (Cut.bulk (2*N)) f w b 2 (2*Q) +
        12*(N:ℝ)^2 * #r.primeFactors / Z := by
  let y := restrictTo w b f
  have c : ∀ n ∈ Cut.bulk (2*N), ‖y n‖ ≤ 1 := by
    intro n hn
    dsimp [y,restrictTo]
    split
    · exact cap n hn
    simp
  have g : ∀ n ∈ Cut.bulk (2*N), ‖gated r y n - y n‖ ≤ 1 := by
    intro n hn
    unfold gated
    split
    · simp
    simpa using c n hn
  have d : Supp (Cut.bulk (2*N)) y Z := by
    intro n hn b'
    apply s _ hn
    intro u
    exact b' (by simp [y,restrictTo,u])
  refine (loss_band (fun i hi => ?_) p qn band g).trans ?_
  · have := (mem_Ico.mp hi).2
    omega
  refine add_le_add (mul_le_mul_of_nonneg_left (band_sum p band co _ _ _) (by norm_num)) ?_
  refine (mul_le_mul_of_nonneg_left (masker _ r y c pr z d) (by positivity)).trans_eq ?_
  push_cast
  ring

set_option maxHeartbeats 950000 in
theorem log_primes (p : 0 < r) (a : r ≤ H^3) :
    (#r.primeFactors:ℝ) ≤ 2 + 6*Real.log H := by
  have z := Center.card_separation p a (show 0 < (2:ℕ) by decide)
  rw [Nat.cast_ofNat,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at z
  have t : 0 ≤ Real.log H := Real.log_natCast_nonneg _
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Real.log 2 from by linarith [Real.log_two_gt_d9])
  nlinarith only [z,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le t, t]

end
end R124.Paper.Moving
end

-- R124Port.MovingStrand
section
namespace R124.Paper.Moving
open Finset Filter MeasureTheory Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {q A d S X Q w b N H R M Z r m n t k : ℕ} {f g : ℕ → ℂ} {x y η : ℝ}
variable {I J : Finset ℕ}

set_option maxHeartbeats 950000 in
def Shifted (N Z k : ℕ) (f : ℕ → ℂ) :=
  Cut.strand (2*N) Z k f ∧ ∀ n ∈ Cut.bulk (2*N), f n ≠ 0 → N < n

set_option maxHeartbeats 950000 in
theorem Shifted.cap (h : Shifted N Z k f) (n : ℕ) : ‖f n‖ ≤ 1 := by
  obtain ⟨⟨s,t,_,_,_,rfl | ⟨g,z,b,v,_,_,_,d,rfl⟩⟩,_⟩ := h
  · unfold primeCut;split <;> simp
  · unfold Cut.part;split
    · exact d n ‹_›
    simp

set_option maxHeartbeats 950000 in
theorem Shifted.supp (h : Shifted N Z k f) (zn : Z ≤ N) :
    Supp (Cut.bulk (2*N)) f Z := by
  intro n hn b
  have y := h.2 n hn b
  obtain ⟨s,t,_,_,_,rfl | ⟨g,z,u,v,_,_,_,_,rfl⟩⟩ := h.1
  · unfold primeCut at b
    split at b
    · rename_i h'
      intro p hp e
      have d : p = n := (Nat.prime_dvd_prime_iff_eq hp h'.2).mp e
      exact d.symm ▸ (zn.trans_lt y)
    contradiction
  · apply Cut.rough_support (v:=v) (u₀:=u) (f:=g) n (by omega)
    intro e
    exact b (by simp [Cut.part,e])

set_option maxHeartbeats 950000 in
theorem Shifted.compare (h : Shifted N Z k f) (r w b q : ℕ) :
    variance (Ioc N (2*N)) (gated r (restrictTo w b f)) q =
    variance (Cut.bulk (2*N)) (gated r (restrictTo w b f)) q := by
  let y := gated r (restrictTo w b f)
  have s : Ioc N (2*N) ⊆ Cut.bulk (2*N) := by
    intro i hi
    obtain ⟨i₁,i₂⟩ := mem_Ioc.mp hi
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have e (n) (hn : n ∈ Cut.bulk (2*N)) (c : n ∉ Ioc N (2*N)) : y n = 0 := by
    have u : f n = 0 := by
      by_contra k
      exact c (mem_Ioc.mpr ⟨h.2 _ hn k,by have := (mem_Ico.mp hn).2; omega⟩)
    simp [y,gated,restrictTo,u]
  unfold variance
  refine sum_congr rfl fun i _ => ?_
  rw [Dispersion.defect,Dispersion.defect,sum_subset s]
  intro n hn d
  change y n * _ = 0
  rw [e n hn d,zero_mul]

set_option maxHeartbeats 950000 in
def power (A : ℕ) := Cut.exponent (2*A+5) 2

set_option maxHeartbeats 950000 in
theorem price (A : ℕ) (t : 16 ≤ x) (g : 0 < y) (b : y ≤ x^2) {p : ℝ}
    (r : 0 ≤ p) (a : p ≤ 2+6*y) (z : x^(2*A+5) ≤ (Z:ℝ)) (N : ℕ) :
    2 * (4 * (↑(2*N:ℕ):ℝ)^2 / x^(2*A+5)) + 12*N^2 * p / (Z:ℝ) ≤
      (N:ℝ)^2 / y^A := by
  have xp : 1 ≤ x := by linarith
  have xu : 0 < x := by linarith
  have u : x^2 ≤ x^5 := pow_le_pow_right₀ xp (by decide)
  have m : 32 + 12*p ≤ x^5 := by
    have v := pow_le_pow_right₀ xp (by decide : 3 ≤ 5)
    have h : 16^3*x^2 ≤ x^5 := by
      rw [show (5:ℕ) = 3+2 from rfl,pow_add]
      gcongr
    nlinarith
  push_cast
  calc
    _ ≤ 2*(4*(2*N:ℝ)^2/x^(2*A+5)) + 12*(N:ℝ)^2*p/x^(2*A+5) := by gcongr
    _ = (N:ℝ)^2*(32+12*p)/x^(2*A+5) := by ring
    _ ≤ (N:ℝ)^2*x^5/x^(2*A+5) := by gcongr
    _ = (N:ℝ)^2/(x^2)^A := by rw [pow_add,pow_mul];field_simp
    _ ≤ _ := by gcongr

end
end R124.Paper.Moving
end

-- R124Port.MovingBand
section
namespace R124.Paper.Moving
open Finset Filter MeasureTheory Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {q A d S X Q w b N H R M Z r m n t k : ℕ} {f g : ℕ → ℂ} {x y η : ℝ}
variable {I J : Finset ℕ}

set_option maxHeartbeats 950000 in
theorem masked (hg : Center.PrimitiveGRH) (a k : ℕ) (e : 0 < η) :
    ∀ᶠ H : ℕ in atTop, ∀ {N w b Q Z r : ℕ} {J : Finset ℕ} {f : ℕ → ℂ},
    (H:ℝ) ≤ (↑(2*N:ℕ):ℝ)^400 → 0 < Q → Q ≤ N → 0 < w → b ∈ units w →
    J ⊆ Ico Q (2*Q) → (∀ q ∈ J, w.Coprime q) →
    (↑(w*(2*Q):ℕ):ℝ) ≤ (↑(2*N:ℕ):ℝ)^(1-η) →
    0 < r → r ≤ H^3 → Z ≤ N → height (2*N)^(power a) ≤ Z → Shifted N Z k f →
    ∑ q ∈ J, variance (Ioc N (2*N)) (gated r (restrictTo w b f)) q ≤
      (N:ℝ)^2/Real.log H^a := by
  have tn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have lt := Real.tendsto_log_atTop.comp tn
  have c := Cut.transfer_event (Cut.strand_class hg (2*a+5) k e) 400
  have d := Cut.transfer_event (lt.eventually_ge_atTop 400) 400
  filter_upwards [tn.eventually c,tn.eventually d,lt.eventually_gt_atTop 0]
    with H w' y z
  intro N w b Q Z r J f u p l wp bb j g y' rp hr zn zp h
  have x : 400 ≤ Real.log (↑(2*N:ℕ):ℝ) := y _ u
  have x' : 2 ≤ Real.log (↑(2*N:ℕ):ℝ) := by linarith
  have y₀ : 0 < Real.log H := z
  have v : Real.log H ≤ Real.log (↑(2*N:ℕ):ℝ)^2 := by
    have hp : (0:ℝ) < H := by
      have b : H ≠ 0 := fun a => (by simp [a] at y₀)
      positivity
    have t := Real.log_le_log hp u
    rw [Real.log_pow] at t
    norm_num only [Nat.cast_ofNat] at t
    nlinarith only [t,x]
  have g' := w' (2*N) u wp (mul_pos (show 0 < (2:ℕ) by decide) p) bb y' zp h.1
  have q : 0 < Z := (pow_pos (height_bound x').1 _).trans_le zp
  have u₁ : Real.log (↑(2*N:ℕ):ℝ)^(2*a+5) ≤ (Z:ℝ) := by
    have t := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log (↑(2*N:ℕ):ℝ))
      (height_bound x').2.2 (2*a+5)
    have a' : height (2*N)^(2*a+5) ≤ Z :=
      (Nat.pow_le_pow_right (height_bound x').1
        (show 2*a+5 ≤ power a from by unfold power Cut.exponent;omega)).trans zp
    exact t.trans (by exact_mod_cast a')
  simp only [h.compare]
  refine (masked_band p l j g rp q (fun n _ => h.cap n) (h.supp zn) b).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left g' (by norm_num : (0:ℝ) ≤ 2)) le_rfl).trans ?_
  exact price a (by linarith) y₀ v (by positivity) (log_primes rp hr) u₁ N

end
end R124.Paper.Moving
end

-- R124Port.MovingBDH
section
namespace R124.Paper.Moving
open Finset Filter MeasureTheory Goldbach.Dyadic2k.HighModulus Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {q A d S X Q w b N H R M Z r m n t k : ℕ} {f g : ℕ → ℂ} {x y η : ℝ}
variable {I J : Finset ℕ}

set_option maxHeartbeats 950000 in
def At (H N A : ℕ) (J : Finset ℕ) (α : ℕ → ℝ) :=
  ∀ r : ℕ, 0 < r → r ≤ H →
    (∑ q ∈ J, hbClassVar q (Ioc N (2*N))
      (hbMasked r (fun n => (α n : ℂ)))) ≤ (N:ℝ)^2 / Real.log H^A

set_option maxHeartbeats 950000 in
structure Filtered (H N Q k A : ℕ) (J : Finset ℕ) (α : ℕ → ℝ) (η : ℝ) : Prop where
  given : ∃ w b Z d f, 0 < w ∧ b ∈ units w ∧ (∀ q ∈ J, w.Coprime q) ∧
    (↑(w*(2*Q):ℕ):ℝ) ≤ (↑(2*N:ℕ):ℝ)^(1-η) ∧ 0 < d ∧ d ≤ H^2 ∧
    Z ≤ N ∧ height (2*N)^(power A) ≤ Z ∧ Shifted N Z k f ∧
    ∀ n ∈ Ioc N (2*N), (α n:ℂ) = gated d (restrictTo w b f) n

set_option maxHeartbeats 950000 in
theorem var_congr (h : ∀ n ∈ I, f n = g n) (q : ℕ) :
    variance I f q = variance I g q := by
  unfold variance
  refine sum_congr rfl fun i _ => ?_
  rw [Dispersion.defect,Dispersion.defect]
  exact congrArg (fun a : ℂ => ‖a‖^2) (sum_congr rfl fun n hn => by rw [h n hn])

set_option maxHeartbeats 950000 in
theorem combined (r d : ℕ) (f : ℕ → ℂ) (n : ℕ) :
    hbMasked r (gated d f) n = gated (r*d) f n := by
  simp only [hbMasked,gated,Nat.coprime_mul_iff_right]
  split_ifs <;> first | rfl | tauto

set_option maxHeartbeats 950000 in
theorem bdh (hg : R124.Paper.Center.PrimitiveGRH) (a k : ℕ) (e : 0 < η) :
    ∀ᶠ H : ℕ in atTop, ∀ {N Q : ℕ} {J : Finset ℕ} {α : ℕ → ℝ},
      (H:ℝ) ≤ (↑(2*N:ℕ):ℝ)^400 → 0 < Q → Q ≤ N → J ⊆ Ico Q (2*Q) →
      Filtered H N Q k a J α η → At H N a J α := by
  filter_upwards [masked hg a k e] with H b
  intro N Q J α u p g v h r rp rs
  obtain ⟨w,c,Z,d,f,wp,hi,hw,l,dp,d₂,zn,zp,x,y⟩ := h.given
  have t : r*d ≤ H^3 := (Nat.mul_le_mul rs d₂).trans_eq (by ring)
  apply le_trans _ (b u p g wp hi v hw l (Nat.mul_pos rp dp) t zn zp x)
  refine sum_le_sum fun q hq => le_of_eq ?_
  rw [var_eq (p.trans_le (mem_Ico.mp (v hq)).1)]
  apply var_congr
  intro n hn
  rw [←combined,hbMasked,hbMasked]
  simp only [y n hn]

end
end R124.Paper.Moving
end

-- R124Port.MovingGood
section
namespace R124.Paper.Moving
open Finset Filter MeasureTheory Goldbach.Dyadic2k.HighModulus Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open MR BB.Move
open JointTenth.Variance (Scale)
variable {H M N Q R K A k p i : ℕ} {S : Finset ℕ} {x : Shell} {w : Rows}
variable {α : ℕ → ℝ} {ε η : ℝ}

set_option maxHeartbeats 950000 in
theorem off_diagonal (e : 0 < ε) (e' : ε < 1/10) : GoodBound ε := by
  have m := Rates.moment_all_of_scaled (Rates.scaledMoment ε e e')
  have f := far_of_entry m (Rates.energy_at ε) Rates.block_bound
  exact good_of_windows (cover ε) (stripBound ε) f

end
end R124.Paper.Moving
end

-- R124Port.MovingZero
section
namespace R124.Paper.Moving
open Finset Filter MeasureTheory Goldbach.Dyadic2k.HighModulus Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open MR BB.Move
open JointTenth.Variance (Scale)
variable {H M N Q R K A k p i : ℕ} {S : Finset ℕ} {x : Shell} {w : Rows}
variable {α : ℕ → ℝ} {ε η : ℝ}

set_option maxHeartbeats 950000 in
def normLoss (H R : ℕ) := 2*(1+Real.log H)^3/R

set_option maxHeartbeats 950000 in
theorem per_row (hp : 0 < Q) (hr : 0 < R) (hr' : 2*R ≤ H)
    (g : Family H Q R x S w) (α : ℕ → ℝ) (h : i ∈ S) :
    (r4ZeroPair i 1 (Ioc N (2*N))
      (r4ZeroU H R (w i) (fun n => (α n:ℂ)) i 1 1)).re / (i:ℝ) ≤
    (normLoss H R / Q) * ∑ r ∈ r4Rs H R,
      hbClassVar i (Ioc N (2*N)) (hbMasked r (fun n => (α n:ℂ))) := by
  have hi := (mem_Ico.mp (g.band _ h)).1
  have ip := hp.trans_le hi
  have ht := center_one ((Nat.mul_pos (by decide : 0 < 2) hr).trans_le hr')
  have h₁ := r4_zero_pair_le ip Nat.one_pos (Nat.coprime_one_right _) (Ioc N (2*N))
    (r4ZeroU H R (w i) (fun n => (α n:ℂ)) i 1 1)
  have h₂ := r4_zero_cauchy (H:=H) (R:=R) (q:=i) (d:=1) (e:=1) (by simpa)
    (Ioc N (2*N)) (w i) (fun n => (α n:ℂ))
  simp only [mul_one] at h₁ h₂
  have j : (∑ r ∈ r4Rs H R, ‖w i 1 r / (r:ℂ)‖^2) ≤ normLoss H R := by
    simpa [normLoss,r4ZeroLoss] using r4_lambda_mass (g.lambda h) hr hr' ht
  refine (div_le_div_of_nonneg_right (h₁.trans h₂) (Nat.cast_nonneg _)).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (div_le_div₀ (by
    have := Real.log_natCast_nonneg H
    unfold normLoss
    positivity) j (by positivity) (by exact_mod_cast hi))
      (sum_nonneg fun _ _ => r4_hb_variance_nonneg _ _ _)

set_option maxHeartbeats 950000 in
theorem zero (hs : Scale H N Q 1 R) (g : Family H Q R x S w)
    (b : At H N (p+5) S α) (hl : 8 ≤ Real.log H) :
    MR.Center.zero H N R α S w ≤ (N:ℝ)^2 / ((Q:ℝ)*Real.log H^p) := by
  have hq := hs.qpos
  have hr := hs.rpos
  have lp : 0 < Real.log H := by linarith
  have hn : 0 ≤ normLoss H R / Q := by unfold normLoss; positivity
  have count : (#(r4Rs H R):ℝ) ≤ 2*R := by
    have c := card_le_card (r4_zero_r_sub H R)
    rw [Nat.card_Ioc,Nat.sub_zero] at c
    exact_mod_cast c
  have logL : 4*(1+Real.log H)^3 ≤ Real.log H^5 := by
    have t := pow_le_pow_left₀ (show 0 ≤ 1+Real.log H by linarith)
      (show 1+Real.log H ≤ 2*Real.log H by linarith) 3
    have y := mul_le_mul_of_nonneg_left
      (show 32 ≤ Real.log H^2 by nlinarith) (show 0 ≤ Real.log H^3 by positivity)
    linarith only [t,y]
  refine (sum_le_sum fun i hi => per_row hs.qpos hs.rpos hs.cap g α hi).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun r h =>
    b r (r4_zero_r_range h).1 ((r4_zero_r_range h).2.2.trans hs.cap)) hn).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right count (by positivity)) hn).trans ?_
  calc
    _ = 4*(1+Real.log H)^3*((N:ℝ)^2/(Q*Real.log H^(p+5))) := by
      unfold normLoss
      field_simp
      ring
    _ ≤ Real.log H^5*((N:ℝ)^2/(Q*Real.log H^(p+5))) :=
      mul_le_mul_of_nonneg_right logL (by positivity)
    _ = _ := by rw [pow_add];field_simp

end
end R124.Paper.Moving
end

-- R124Port.MovingCell
section
namespace R124.Paper.Moving
open Finset Filter MeasureTheory Goldbach.Dyadic2k.HighModulus Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open MR BB.Move
open JointTenth.Variance (Scale)
variable {H M N Q R K A k p i : ℕ} {S : Finset ℕ} {x : Shell} {w : Rows}
variable {α : ℕ → ℝ} {ε η : ℝ}

set_option maxHeartbeats 950000 in
theorem root_size [R6Large H] (z : Rates.Fit ε H M N Q R A K) :
    (H:ℝ) ≤ (↑(2*N:ℕ):ℝ)^400 := by
  have p : (0:ℝ) < H := r6_pos
  have h := r6_mono (H:=H)
    (show 1 ≤ r6Log H N*(↑(400:ℕ):ℝ) by norm_num; linarith only [z.nlo])
  rw [Real.rpow_one,Real.rpow_mul_natCast p.le,r6_log_eq z.np] at h
  exact h.trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _)

set_option maxHeartbeats 950000 in
def spend (p : ℕ) := (MR.Row.target p + 1) + 5

set_option maxHeartbeats 950000 in
theorem cell_of_band (e : 0 < ε) (e' : ε < 1/10) (p : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
    ∀ (x : Shell), Site ε H x → ∀ M N (B α : Wang2.Pack.Weight), Rect H M N x B α →
      ∀ Q R A K, Params ε H M N Q R A K → ∀ S w, Family H Q R x S w →
      Selected H R A K x S w → At H N (spend p) S α →
      cellCost H R S w (fun q => centered H x.J q (α * B)) ≤ Wang2.Pack.save H p := by
  let l := MR.Row.target p
  have t := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by decide)
  have g := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp t
  filter_upwards [off_diagonal e e' (l+1), badSharpBound ε (l+1), badZeroBound ε (l+1),
    mixedBound ε (l+1), ppBound ε (l+1), g.eventually_ge_atTop (BB.Move.mass+8),
    t.eventually (MR.Row.eventually_loss (l+r4EnergyPow 1+2))] with
    k h₁ h₂ h₃ h₄ h₅ hl hv H x hx M N B α hr Q R A K hq S w hw hsel hb
  have z : BB.Move.mass+8 ≤ Real.log H := hl
  have b : 8 ≤ Real.log H := by linarith only [z,BB.Move.mass_nonneg]
  refine MR.Row.cost hr hq.scale hw (by linarith) hv ?_
  have u : BB.Move.mass * M * MR.Center.zero H N R α S w ≤ BB.Move.mass * r4V0 H M N Q 1 (l+1) := by
    have a := zero (p:=l+1) hq.scale hw hb b
    refine (mul_le_mul_of_nonneg_left a (mul_nonneg BB.Move.mass_nonneg (Nat.cast_nonneg _))).trans_eq ?_
    unfold r4V0
    rw [Nat.cast_one,mul_one]
    ring
  have t₁ := h₁ x hx M N B α hr Q R A K hq S w hw hsel
  have t₂ := (abs_le.mp (h₂ x hx M N B α hr Q R A K hq S w hw)).2
  have t₃ := (abs_le.mp (h₃ x hx M N B α hr Q R A K hq S w hw)).1
  have t₄ := (abs_le.mp (h₄ x hx M N B α hr Q R A K hq S w hw)).2
  have t₅ := (abs_le.mp (h₅ x hx M N B α hr Q R A K hq S w hw)).2
  have pay := r5_pay (H:=H) M N Q 1 l (show BB.Move.mass+6 ≤ Real.log H by linarith) (by linarith)
  have j := MR.Center.expansion (N:=N) hq.scale.qpos hw M α
  change smoothCost H M N R x α S w ≤ r4V0 H M N Q 1 l
  change part H N R α S w (goodJJ x.J M) ≤ r4V0 H M N Q 1 (l+1) at t₁
  dsimp only [H] at j u pay t₁ ⊢
  linarith only [j,u,pay,t₁,t₂,t₃,t₄,t₅]

set_option maxHeartbeats 950000 in
theorem cell (hg : R124.Paper.Center.PrimitiveGRH) (e : 0 < ε) (e' : ε < 1/10)
    (y : 0 < η) (p i : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
    ∀ (x : Shell), Site ε H x → ∀ M N (B α : Wang2.Pack.Weight), Rect H M N x B α →
      ∀ Q R A K, Params ε H M N Q R A K → ∀ S w, Family H Q R x S w →
      Selected H R A K x S w → Filtered H N Q i (spend p) S α η →
      cellCost H R S w (fun q => centered H x.J q (α * B)) ≤ Wang2.Pack.save H p := by
  have t := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by decide)
  filter_upwards [cell_of_band e e' p,t.eventually r6_large,t.eventually (bdh hg (spend p) i y)]
    with k f g h H x hx M N B α hr Q R A K hq J w hw hs a
  have : R6Large H := g
  exact f x hx M N B α hr Q R A K hq J w hw hs
    (h (root_size hq.fit) hq.scale.qpos ((by have := hq.scale.qsmall;omega): Q ≤ N)
      (fun _ => hw.band _) a)

end
end R124.Paper.Moving
end

-- R124Port.MovingShift
section
namespace R124.Paper.Moving
open Finset Filter MeasureTheory Goldbach.Dyadic2k.HighModulus Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open MR BB.Move
open JointTenth.Variance (Scale)
variable {H M N Q R K A k p i : ℕ} {S : Finset ℕ} {x : Shell} {w : Rows}
variable {α : ℕ → ℝ} {ε η : ℝ}

variable {a : ℤ} {q : ℕ}

set_option maxHeartbeats 950000 in
def rep (H : ℕ) (a : ℤ) :=
  (a + (↑(H^10).factorial:ℤ)*(a.natAbs+1)).toNat

set_option maxHeartbeats 950000 in
def site (H : ℕ) (a : ℤ) : Shell :=
  ⟨a,rep H a,H/4,H/2,1,fun _ => 0⟩

set_option maxHeartbeats 950000 in
theorem rep_pos (H : ℕ) (a : ℤ) :
    0 < a + (↑(H^10).factorial:ℤ)*(a.natAbs+1) := by
  have p : (1:ℤ) ≤ (↑(H^10).factorial:ℤ) := by exact_mod_cast Nat.factorial_pos (H^10)
  have b := le_mul_of_one_le_left (show (0:ℤ) ≤ a.natAbs+1 by omega) p
  omega

set_option maxHeartbeats 950000 in
theorem rep_congr (p : 0 < q) (e : q ≤ H^10) (a : ℤ) :
    (rep H a:ℤ) ≡ a [ZMOD (q:ℤ)] := by
  have h : (q:ℤ) ∣ (↑(H^10).factorial:ℤ) := by exact_mod_cast Nat.dvd_factorial p e
  symm
  rw [rep,Int.toNat_of_nonneg (rep_pos H a).le,Int.modEq_iff_dvd,add_sub_cancel_left]
  exact dvd_mul_of_dvd_left h _

set_option maxHeartbeats 950000 in
theorem unit_iff (q : ℕ) (a : ℤ) : IsUnit (a : ZMod q) ↔ a.natAbs.Coprime q := by
  refine ⟨?_,Box.unit_cast⟩
  intro g
  apply (ZMod.isUnit_iff_coprime _ _).mp
  rcases le_total a 0 with h|h
  · have u : (↑a.natAbs:ℤ) = -a := (Int.natCast_natAbs a).trans (abs_of_nonpos h)
    simpa only [Int.cast_natCast] using
      (show IsUnit (↑(↑a.natAbs:ℤ):ZMod q) by rw [u,Int.cast_neg];exact g.neg)
  · have u : (↑a.natAbs:ℤ) = a := (Int.natCast_natAbs a).trans (abs_of_nonneg h)
    simpa only [Int.cast_natCast] using
      (show IsUnit (↑(↑a.natAbs:ℤ):ZMod q) by rw [u];exact g)

set_option maxHeartbeats 950000 in
theorem lift_shift (e : 0 < ε) (e' : ε < 1/10) (h : 8 ≤ H)
    (ha : a ≠ 0) (z : (a.natAbs:ℝ) ≤ (H:ℝ)^(1+0.30*ε:ℝ)) :
    Site ε H (site H a) := by
  have h₀ : 8 ≤ (H:ℝ) := by exact_mod_cast h
  have lo : 1 ≤ (H:ℝ) := by linarith
  have hp : (0:ℝ) < H := by linarith
  have y : (2:ℝ) ≤ (H:ℝ)^((1:ℝ)/2) := by
    rw [←Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have w : 2*a.natAbs ≤ H^2 := by
    have w' := mul_le_mul y z (Nat.cast_nonneg _) (by positivity)
    rw [←Real.rpow_add hp] at w'
    have t := w'.trans (Real.rpow_le_rpow_of_exponent_le lo
      (show (1:ℝ)/2+(1+0.30*ε) ≤ (↑(2:ℕ):ℝ) by norm_num;linarith only [e']))
    rw [Real.rpow_natCast] at t
    exact_mod_cast t
  refine ⟨e,e',h,le_rfl,le_rfl,?_,ha,z,w,?_,fun q p v => rep_congr p v a,
    ?_,le_rfl,?_,?_,?_,?_,?_⟩
  · change H/4 < H/2;omega
  · change 0 < rep H a
    unfold rep
    have := rep_pos H a
    omega
  · intro q p v
    have t := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (rep_congr p v a)
    rw [Int.cast_natCast] at t
    change (rep H a).Coprime q ↔ a.natAbs.Coprime q
    rw [← ZMod.isUnit_iff_coprime,t,unit_iff]
  · exact Real.one_le_rpow lo ((show (0:ℝ) ≤ 0.54 by norm_num).trans (le_max_left _ _))
  · exact Real.one_le_rpow lo (by norm_num)
  · exact lo
  · intro n; simp [site]
  · intro X Y Z _ _ _ _
    refine ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun n => ?_,fun n => ?_,fun n => ?_,?_⟩
    all_goals simp [site]

end
end R124.Paper.Moving
end

-- R124Port.MovingRect
section
namespace R124.Paper.Moving
open Finset Filter MeasureTheory Goldbach.Dyadic2k.HighModulus Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open MR BB.Move
open JointTenth.Variance (Scale)
variable {H M N Q R K A k p i : ℕ} {S : Finset ℕ} {x : Shell} {w : Rows}
variable {α : ℕ → ℝ} {ε η : ℝ}

variable {a : ℤ} {q b r : ℕ} {B F : Wang2.Pack.Weight}

set_option maxHeartbeats 950000 in
theorem kernel (p : 0 < q) (e : q ≤ H^10) (a : ℤ) (m n : ℕ) :
    (hbKernel (rep H a) q (m*n):ℂ) = Bad.discrepancy a q m n := by
  have v : (m*n) % q = rep H a % q ↔ (q:ℤ) ∣ (n:ℤ)*m - a := by
    change m*n ≡ rep H a [MOD q] ↔ _
    rw [← Int.natCast_modEq_iff, ← Int.modEq_iff_dvd,mul_comm (n:ℤ),←Nat.cast_mul]
    have z := rep_congr p e a
    exact ⟨fun h => (h.trans z).symm,fun h => h.symm.trans z.symm⟩
  unfold hbKernel Bad.discrepancy Spectral.hit Bad.uniform
  simp only [v,Nat.coprime_mul_iff_left,one_div,Complex.ofReal_sub,apply_ite (Complex.ofReal),
    Complex.ofReal_one,Complex.ofReal_zero,Complex.ofReal_inv,Complex.ofReal_natCast]

set_option maxHeartbeats 950000 in
def sumError (M N : ℕ) (a : ℤ) (B F : ℕ → ℝ) (q : ℕ) :=
  ∑ m ∈ (Ioc M (2*M)).filter Odd, ∑ n ∈ Ioc N (2*N),
      (B m:ℂ) * (F n:ℂ) * Bad.discrepancy a q m n

set_option maxHeartbeats 950000 in
theorem sum_eq (h : Rect H M N (site H a) B F) (p : 0 < q) (e : q ≤ H^10) :
    (centered H (site H a).J q (F*B) : ℂ) = sumError M N a B F q := by
  rw [MR.Row.rectangle h]
  change (r4Rect (rep H a) M N B F q : ℂ) = _
  simp only [sumError,r4Rect,Complex.ofReal_sum,Complex.ofReal_mul,kernel p e]

set_option maxHeartbeats 950000 in
theorem range (s : Scale H N Q 1 R) (n : N ≤ H) (v : b ∈ Ico Q (2*Q)) (g : r ∈ r4Rs H R) :
    0 < b*r ∧ b*r ≤ H^10 := by
  have h := r4_zero_r_range g
  have d := s.qpos.trans_le (mem_Ico.mp v).1
  have j := (mem_Ico.mp v).2.le.trans (s.qsmall.trans n)
  refine ⟨Nat.mul_pos d h.1, (Nat.mul_le_mul j (h.2.2.trans s.cap)).trans ?_⟩
  rw [←sq]
  exact Nat.pow_le_pow_right (d.trans_le j) (by decide)

set_option maxHeartbeats 950000 in
theorem physical (hg : R124.Paper.Center.PrimitiveGRH) (e : 0 < ε) (e' : ε < 1/10)
    (y : 0 < η) (p i : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
    ∀ a : ℤ, a ≠ 0 → (a.natAbs:ℝ) ≤ (H:ℝ)^(1+0.30*ε:ℝ) →
    ∀ M N (B F : Wang2.Pack.Weight), Rect H M N (site H a) B F →
      ∀ Q R A K, Params ε H M N Q R A K → ∀ S w, Family H Q R (site H a) S w →
      Selected H R A K (site H a) S w → Filtered H N Q i (spend p) S F η →
      ∑ b ∈ S, (b.divisors.card:ℝ)^2 *
        ‖∑ r ∈ r4Rs H R, w b 1 r * sumError M N a B F (b*r)‖ ≤ (H:ℝ)/Real.log H^p := by
  have t := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by decide)
  filter_upwards [cell hg e e' y p i,t.eventually_ge_atTop 8] with
    k h j H a z u M N B F hr Q R A K hq S w hw hs hf
  refine le_trans (le_of_eq ?_) (h _ (lift_shift e e' j z u) M N B F hr Q R A K hq S w hw hs hf)
  unfold cellCost
  refine sum_congr rfl fun b hb => congrArg (_ * ·) (congrArg (‖·‖) (sum_congr rfl fun r gr => ?_))
  have j := (Nat.le_mul_of_pos_left N hq.fit.mp).trans hq.fit.mu
  have m := range hq.scale j (hw.band b hb) gr
  rw [sum_eq hr m.1 m.2]

end
end R124.Paper.Moving
end

-- R124Port.MovingParams
section
namespace R124.Paper.Moving
open Finset Filter MeasureTheory Goldbach.Dyadic2k.HighModulus Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open MR BB.Move
open JointTenth.Variance (Scale)
variable {H M N Q R K A k p i : ℕ} {S : Finset ℕ} {x : Shell} {w : Rows}
variable {α : ℕ → ℝ} {ε η : ℝ}

variable {a : ℤ} {q b r : ℕ} {B F : Wang2.Pack.Weight}

variable [R6Large H]

set_option maxHeartbeats 950000 in
theorem factor (h : Rates.Fit ε H M N Q R A K) :
    2*Q ≤ N ∧ 2*R ≤ H ∧ ((Q*R:ℕ):ℝ) ≤ (H:ℝ)^(0.598:ℝ) := by
  have y := r6_cst (H:=H) (by norm_num : 0 ≤ (2:ℝ)) (by norm_num)
  have q := r6_up (H:=H) h.qp
  have r := r6_up (H:=H) h.rp
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast ((y.times q).raise (b:=r6Log H N)
      (by norm_num [r6ι];linarith only [h.qhi])).le.trans_eq (r6_log_eq h.np)
  · exact_mod_cast ((y.times r).raise (b:=1)
      (by norm_num [r6ι];linarith only [h.nlo,h.total])).le.trans_eq (Real.rpow_one _)
  · rw [Nat.cast_mul]
    exact ((q.times r).raise (by linarith only [h.qhi,h.total])).le

set_option maxHeartbeats 950000 in
theorem mixed (h : Rates.Fit ε H M N Q R A K) :
    JointTenth.Variance.Mixed H M Q 1 R := by
  have y := r6_cst (H:=H) (by norm_num : 0 ≤ (64:ℝ)) le_rfl
  have z := (y.power 5).of_le (show (0:ℝ) ≤ 10000000*8 by norm_num) (by norm_num)
  have qr : R6Up H ((Q*R:ℕ):ℝ) 0.598 := ⟨by positivity,(factor h).2.2⟩
  have u := ((r6_exact H (2*r6η)).times ((z.times qr).times (r6_up h.np))).raise (b:=1)
    (by norm_num [r6η,r6ι];linarith only [h.nhi])
  have j : (H:ℝ) ≤ 10000000*M*N := by exact_mod_cast h.ml
  have t := u.le.trans ((Real.rpow_one _).le.trans j)
  have p : (0:ℝ) < N := by exact_mod_cast h.np
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (10000000:ℝ)*N)
  push_cast at t
  push_cast
  linarith only [t]

set_option maxHeartbeats 950000 in
theorem params (h : Rates.Fit ε H M N Q R A K) : Params ε H M N Q R A K := by
  have j := factor h
  have z : Real.log N / Real.log H < 4399 / 10000 := h.nhi.trans_lt (by norm_num)
  refine ⟨h,⟨h.qp,by decide,h.rp,rfl,j.2.1,j.1,z,?_⟩,mixed h,j.2.2⟩
  rw [r4ZeroE,ite_eq_left z,mul_one,mul_one]
  exact (((r6_up (H:=H) h.qp).times (r6_exact H (1/1000000))).raise
    (b:=r6Log H N) (by linarith only [h.qhi])).le.trans_eq (r6_log_eq h.np)

set_option maxHeartbeats 950000 in
theorem width (h : Rates.Fit ε H M N Q R A K)
    {u : ℕ} (v : (u:ℝ) ≤ (H:ℝ)^r6η) :
    (↑(u*(2*Q):ℕ):ℝ) ≤ (↑(2*N:ℕ):ℝ)^(1-r6η) := by
  have a : R6Up H (u:ℝ) r6η := ⟨by positivity,v⟩
  have y := r6_cst (H:=H) (by norm_num : 0 ≤ (2:ℝ)) (by norm_num)
  have j := (a.times (y.times (r6_up h.qp))).raise (b:=r6Log H N*(1-r6η))
    (by norm_num [r6η,r6ι]; linarith only [h.nhi,h.qhi])
  have x := j.le
  have p : (0:ℝ) < H := r6_pos
  rw [Real.rpow_mul p.le,r6_log_eq h.np] at x
  push_cast
  exact x.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg (α:=ℝ) N)])
    (by norm_num [r6η]))

end
end R124.Paper.Moving
end

-- R124Port.MovingRows
section
namespace R124.Paper.Moving
open Finset Filter MeasureTheory Goldbach.Dyadic2k.HighModulus Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open MR BB.Move
open JointTenth.Variance (Scale)
variable {H M N Q R K A k p i : ℕ} {S : Finset ℕ} {x : Shell} {w : Rows}
variable {α : ℕ → ℝ} {ε η : ℝ}

variable {a : ℤ} {q b r : ℕ} {B F : Wang2.Pack.Weight}
variable {u v : ℕ → ℝ}

set_option maxHeartbeats 950000 in
structure Block (H A : ℕ) (a : ℤ) (u : ℕ → ℝ) : Prop where
  cap : ∀ n, |u n| ≤ 1
  band : WangS1.InBox A u
  odd : ∀ n, u n ≠ 0 → Odd n
  unit : ∀ n, u n ≠ 0 → a.natAbs.Coprime n
  rough : ∀ n, u n ≠ 0 → ∀ p ∈ r3Primes H, ¬ p ∣ n

set_option maxHeartbeats 950000 in
theorem Block.primes (h : Block H A a u) {n : ℕ} (p : u n ≠ 0) : WangS1.PrimeSupport H n := by
  have w := (h.odd n p).pos
  refine ⟨w,?_⟩
  rw [roughMask_apply,ite_eq_left]
  exact ⟨w.ne',fun l _ hd e => h.rough n p l e hd⟩

set_option maxHeartbeats 950000 in
def row (H R : ℕ) (u v : ℕ → ℝ) : Rows :=
  fun _ _ r => if r ∈ r4Rs H R then (divisorConvolution u v r:ℂ) else 0

set_option maxHeartbeats 950000 in
theorem row_eq (z : r ∈ r4Rs H R) (u v : ℕ → ℝ) (d b : ℕ) :
    row H R u v b d r = (divisorConvolution u v r:ℂ) := ite_eq_left z

set_option maxHeartbeats 950000 in
theorem row_bound (x : Block H A a u) (y : Block H K a v) (r : ℕ) :
    ‖(divisorConvolution u v r:ℂ)‖ ≤ (r.divisors.card:ℝ) := by
  rw [Complex.norm_real,divisorConvolution]
  calc
    _ ≤ ∑ _ ∈ r.divisors, (1:ℝ) := by
      apply norm_sum_le_of_le
      intro d _
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul_of_nonneg_right (x.cap d) (abs_nonneg _)).trans (by simpa using y.cap (r/d))
    _ = _ := by simp

set_option maxHeartbeats 950000 in
theorem row_unit (x : Block H A a u) (y : Block H K a v) (r : ℕ) (e : divisorConvolution u v r ≠ 0) :
    a.natAbs.Coprime r := by
  obtain ⟨d,k,l⟩ := exists_ne_zero_of_sum_ne_zero e
  have z := mul_ne_zero_iff.mp l
  simpa only [Nat.mul_div_cancel' (Nat.mem_divisors.mp k).1] using
    (x.unit d z.1).mul_right (y.unit _ z.2)

set_option maxHeartbeats 950000 in
theorem selected [R6Large H] (x : Block H A a u) (y : Block H K a v)
    (f : ∀ t, v t ≠ 0 → Squarefree t) (R : ℕ) (S : Finset ℕ) :
    Selected H R A K (site H a) S (row H R u v) := by
  let z : BB.Rates.Shape H 0 R A K (row H R u v 0) :=
    ⟨u,v,by simpa using x.cap,by simpa using y.cap,fun _ h => x.primes h,
      fun _ h => y.primes h,x.band,y.band,fun _ hr => row_eq hr u v 1 0⟩
  refine ⟨{(0,0)},fun _ => (0,0),fun _ => row H R u v 0,?_,fun _ _ => mem_singleton_self _,
    fun _ _ => rfl,fun _ _ => ⟨z,f,y.unit,x.unit⟩⟩
  rw [card_singleton,Nat.cast_one]
  exact Real.one_le_rpow (R6Large.large (H:=H)).le (by norm_num)

set_option maxHeartbeats 950000 in
theorem family (z : Site ε H (site H a)) (h : Rates.Fit ε H M N Q R A K)
    (g : Scale H N Q 1 R) (x : Block H A a u) (y : Block H K a v)
    (j : S ⊆ Ico Q (2*Q)) (c : ∀ b ∈ S, a.natAbs.Coprime b) :
    Family H Q R (site H a) S (row H R u v) := by
  have ht : H ≤ H^10 := Nat.le_self_pow (by decide) H
  have t := (Nat.le_mul_of_pos_left N h.mp).trans h.mu
  refine ⟨fun _ e => j e,?_,?_,fun _ _ r e => (row_eq e u v 1 _).symm ▸ row_bound x y r⟩
  · intro b hb
    obtain ⟨l,r⟩ := mem_Ico.mp (j hb)
    exact (z.unit b (h.qp.trans_le l) (r.le.trans (g.qsmall.trans (t.trans ht)))).mpr (c _ hb)
  · intro b _ d r hx
    have m : r ∈ r4Rs H R := by by_contra k;exact hx (ite_eq_right k)
    rw [row_eq m] at hx
    obtain ⟨p,_,s⟩ := r4_zero_r_range m
    exact (z.unit r p (s.trans (g.cap.trans ht))).mpr
      (row_unit x y r (fun l => hx (by rw [l,Complex.ofReal_zero])))

end
end R124.Paper.Moving
end

-- R124Port.MovingFold
section
namespace R124.Paper.Moving
open Finset Filter MeasureTheory Goldbach.Dyadic2k.HighModulus Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open MR BB.Move
open JointTenth.Variance (Scale)
variable {H M N Q R K A k p i : ℕ} {S : Finset ℕ} {x : Shell} {w : Rows}
variable {α : ℕ → ℝ} {ε η : ℝ}

variable {a : ℤ} {q b r : ℕ} {B F : Wang2.Pack.Weight}
variable {u v : ℕ → ℝ}

set_option maxHeartbeats 950000 in
theorem in_dyad {n : ℕ} (x : n ∈ Ico (2^k) (2*2^k)) : r4Dyad n = 2^k := by
  obtain ⟨p,q⟩ := mem_Ico.mp x
  rw [r4Dyad,Nat.log_eq_of_pow_le_of_lt_pow p (by rwa [pow_succ'])]

set_option maxHeartbeats 950000 in
theorem mult_mem (x : Block H A a u) (y : Block H K a v)
    {d l : ℕ} (h : u d ≠ 0) (g : v l ≠ 0) (t : A*K = 2^k) :
    d*l ∈ r4Rs H (A*K) ∪ r4Rs H (2*(A*K)) := by
  obtain ⟨a₁,a₂⟩ := x.band _ h
  obtain ⟨b₁,b₂⟩ := y.band _ g
  have z := Nat.odd_mul.mpr ⟨x.odd _ h,y.odd _ g⟩
  have ra : roughMask (r3Primes H : Set ℕ) (d*l) = 1 := by
    rw [roughMask_apply,ite_eq_left]
    refine ⟨z.pos.ne',fun p pp dv hp => ?_⟩
    exact (pp.dvd_mul.mp dv).elim (x.rough d h p hp) (y.rough l g p hp)
  rw [mem_union,t]
  by_cases e : d*l < 2*2^k
  · have l₁ := t.symm.le.trans (Nat.mul_le_mul a₁ b₁)
    exact Or.inl (mem_filter.mpr ⟨r4_mem_band z (in_dyad (mem_Ico.mpr ⟨l₁,e⟩)),ra⟩)
  · have l₁ := le_of_not_gt e
    have u₁ := (Nat.mul_lt_mul_of_lt_of_lt a₂ b₂).trans_eq
      (show 2*A*(2*K)=2*(2*2^k) by rw [←t];ring)
    have e₁ : r4Dyad (d*l) = 2*2^k := by
      rw [←pow_succ']
      apply in_dyad
      rw [pow_succ']
      exact mem_Ico.mpr ⟨l₁,u₁⟩
    exact Or.inr (mem_filter.mpr ⟨r4_mem_band z e₁,ra⟩)

set_option maxHeartbeats 950000 in
theorem disjoint (H R : ℕ) : Disjoint (r4Rs H R) (r4Rs H (2*R)) := by
  refine disjoint_left.mpr fun r e f => ?_
  have h := (mem_Ico.mp (mem_filter.mp (mem_filter.mp e).1).1).2
  exact not_le.mpr h (r4_zero_r_range f).2.1

set_option maxHeartbeats 950000 in
theorem convolution (J : Finset ℕ) (u v : ℕ → ℝ) (f : ℕ → ℂ) :
    ∑ r ∈ J, (divisorConvolution u v r:ℂ) * f r =
    ∑ dl ∈ J.biUnion Nat.divisorsAntidiagonal, (u dl.1:ℂ) * (v dl.2:ℂ) * f (dl.1*dl.2) := by
  have h : Set.PairwiseDisjoint (J:Set ℕ) Nat.divisorsAntidiagonal := by
    intro a _ b _ ne
    exact disjoint_left.mpr fun _ ha hb => ne
      ((Nat.mem_divisorsAntidiagonal.mp ha).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hb).1)
  rw [sum_biUnion h]
  refine sum_congr rfl fun r _ => ?_
  rw [divisorConvolution,← Nat.sum_divisorsAntidiagonal (fun i j => u i * v j),
    Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [Complex.ofReal_mul,(Nat.mem_divisorsAntidiagonal.mp hi).1]

set_option maxHeartbeats 950000 in
theorem fold (x : Block H A a u) (y : Block H K a v)
    (t : A*K = 2^k) (f : ℕ → ℂ) :
    (∑ d ∈ Ico A (2*A), ∑ l ∈ Ico K (2*K), (u d:ℂ)*v l*f (d*l)) =
      (∑ r ∈ r4Rs H (A*K), (divisorConvolution u v r:ℂ)*f r) +
      ∑ r ∈ r4Rs H (2*(A*K)), (divisorConvolution u v r:ℂ)*f r := by
  rw [←sum_union (disjoint H _),convolution,← sum_product']
  let I := Ico A (2*A) ×ˢ Ico K (2*K)
  let J := (r4Rs H (A*K) ∪ r4Rs H (2*(A*K))).biUnion Nat.divisorsAntidiagonal
  let g := fun z : ℕ × ℕ => (u z.1:ℂ)*v z.2*f (z.1*z.2)
  refine (sum_subset (s₁:=I) (s₂:=I ∪ J) (f:=g) subset_union_left ?_).trans
    (sum_subset subset_union_right ?_).symm
  · rintro ⟨i,j⟩ _ ne
    by_cases h : u i = 0
    · simp [g,h]
    by_cases l : v j = 0
    · simp [g,l]
    exact (ne (mem_product.mpr ⟨mem_Ico.mpr (x.band i h),mem_Ico.mpr (y.band j l)⟩)).elim
  · rintro ⟨i,j⟩ _ ne
    by_cases h : u i = 0
    · simp [g,h]
    by_cases l : v j = 0
    · simp [g,l]
    exact (ne (mem_biUnion.mpr ⟨i*j,mult_mem x y h l t,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,(Nat.mul_pos (x.odd i h).pos (y.odd j l).pos).ne'⟩⟩)).elim

end
end R124.Paper.Moving
end

-- R124Port.MovingFit
section
namespace R124.Paper.Moving
open Finset Filter MeasureTheory Goldbach.Dyadic2k.HighModulus Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open MR BB.Move
open JointTenth.Variance (Scale)
variable {H M N Q R K A k p i : ℕ} {S : Finset ℕ} {x : Shell} {w : Rows}
variable {α : ℕ → ℝ} {ε η : ℝ}

variable {a : ℤ} {q b r : ℕ} {B F : Wang2.Pack.Weight}
variable {u v : ℕ → ℝ}

set_option maxHeartbeats 950000 in
structure Sizes (ε : ℝ) (H M N Q A K : ℕ) : Prop where
  np : 0 < N
  qp : 0 < Q
  ap : 0 < A
  kp : 0 < K
  ml : H ≤ 10000000*M*N
  mu : M*N ≤ H
  nlo : 0.003 ≤ r6Log H N
  nhi : r6Log H N ≤ 0.334
  qhi : r6Log H Q + 0.000009 ≤ r6Log H N
  total : r6Log H N + r6Log H A + r6Log H K + r6ι ≤ 0.598
  diag : 2*(r6Log H N+r6Log H A+r6Log H K+r6ι)-1+0.00015+0.60*ε ≤ r6Log H K
  dual : r6Log H K+(r6Log H N-r6Log H Q)/2+0.675*ε ≤ 0.24694

variable [R6Large H]
set_option maxHeartbeats 950000 in
theorem Sizes.mp (h : Sizes ε H M N Q A K) : 0 < M := by
  have p : (0:ℝ) < H := r6_pos
  have t := Nat.cast_pos.mp p
  by_contra! j
  have v := h.ml
  simp only [show M=0 by omega,mul_zero,zero_mul] at v
  omega

set_option maxHeartbeats 950000 in
theorem Sizes.rect (h : Sizes ε H M N Q A K) :
    4 ≤ N ∧ N ≤ M ∧ (N:ℝ) ≤ (H:ℝ)^(1/2:ℝ) := by
  have sqr : (H:ℝ)^(1/2:ℝ) ≤ M := by
    apply le_of_mul_le_mul_right _ (by have := h.np; positivity : (0:ℝ)<10000000*N)
    have g := ((r6_cst (H:=H) (by norm_num : 0 ≤ (64:ℝ)) le_rfl).power 4).of_le
      (show (0:ℝ) ≤ 10000000 by norm_num) (by norm_num)
    have j := (((r6_exact H (1/2)).times (g.times (r6_up h.np))).raise (b:=1)
      (by norm_num [r6ι];linarith only [h.nhi])).le
    rw [Real.rpow_one] at j
    have l : (H:ℝ) ≤ 10000000*M*N := by exact_mod_cast h.ml
    linarith only [j,l]
  have e := ((r6_up (H:=H) h.np).raise (b:=1/2) (by linarith only [h.nhi])).le
  refine ⟨?_,by exact_mod_cast e.trans sqr,e⟩
  exact_mod_cast ((r6_cst (H:=H) (x:=4) (by norm_num) (by norm_num)).raise
    (b:=r6Log H N) (by norm_num [r6ι];linarith only [h.nlo])).le.trans_eq (r6_log_eq h.np)

set_option maxHeartbeats 950000 in
theorem Sizes.fit (h : Sizes ε H M N Q A K) (lo : A*K ≤ R) (hi : R ≤ 2*(A*K)) :
    Rates.Fit ε H M N Q R A K := by
  have p := (Nat.mul_pos h.ap h.kp).trans_le lo
  have u := (r6_cst (H:=H) (by norm_num : 0 ≤ (2:ℝ)) (by norm_num)).times
    ((r6_up h.ap).times (r6_up h.kp))
  have v : (R:ℝ) ≤ (H:ℝ)^(r6ι+(r6Log H A+r6Log H K)) :=
    le_trans (by exact_mod_cast hi : (R:ℝ) ≤ (2:ℝ)*(A*K)) u.le
  rw [← r6_log_eq (H:=H) p] at v
  have l : r6Log H R ≤ r6ι+(r6Log H A+r6Log H K) :=
    le_of_not_gt fun g => v.not_gt (Real.rpow_lt_rpow_of_exponent_lt (R6Large.large (H:=H)) g)
  exact ⟨h.mp,h.np,h.qp,p,h.ap,h.kp,h.ml,h.mu,⟨by rw [mul_assoc];omega,by omega⟩,
    h.nlo,h.nhi,h.qhi,by linarith only [h.total,l],by linarith only [h.diag,l],h.dual⟩

set_option maxHeartbeats 950000 in
structure Long (M : ℕ) (β : ℕ → ℝ) : Prop where
  m : ∀ m, β m ≠ 0 → m ∈ Ioc M (2*M)
  bound : ∀ m, |β m| ≤ 1

set_option maxHeartbeats 950000 in
theorem Long.zero {β : ℕ → ℝ} (h : Long M β) : β 0 = 0 := by
  by_contra e
  exact (Nat.not_lt_zero M) (mem_Ioc.mp (h.m 0 e)).1

set_option maxHeartbeats 950000 in
def Long.toWeight {β : ℕ → ℝ} (h : Long M β) : Wang2.Pack.Weight := ⟨β,h.zero⟩

omit [R6Large H] in
set_option maxHeartbeats 950000 in
theorem Long.cap {β : ℕ → ℝ} (h : Long M β) (l : 1 ≤ Real.log H) (p m : ℕ) :
    |β m| ≤ (Real.log H * (m.divisors.card:ℝ))^p := by
  have u : 0 ≤ Real.log H := by linarith
  by_cases e : m = 0
  · rw [e,h.zero,abs_zero]
    positivity
  have g : (1:ℝ) ≤ #m.divisors :=
    by exact_mod_cast card_pos.mpr ⟨m,Nat.mem_divisors_self _ e⟩
  exact (h.bound m).trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le l g))

set_option maxHeartbeats 950000 in
structure Cluster (M : ℕ) (β : ℕ → ℝ) : Prop where
  m : ∀ m, β m ≠ 0 → m ∈ Ioc M (2*M)
  cap : ∀ m, |β m| ≤ (m.divisors.card:ℝ)^7

set_option maxHeartbeats 950000 in
theorem Long.cluster {β : ℕ → ℝ} (b : Long M β) : Cluster M β := by
  refine ⟨b.m,fun m => ?_⟩
  by_cases e : m = 0
  · rw [e,b.zero,abs_zero];positivity
  have v : (1:ℝ) ≤ #m.divisors :=
    by exact_mod_cast card_pos.mpr ⟨m,Nat.mem_divisors_self _ e⟩
  exact (b.bound m).trans (one_le_pow₀ v)

set_option maxHeartbeats 950000 in
def Cluster.toWeight {β : ℕ → ℝ} (h : Cluster M β) : Wang2.Pack.Weight :=
  ⟨β,by by_contra e;exact (Nat.not_lt_zero M) (mem_Ioc.mp (h.m 0 e)).1⟩

set_option maxHeartbeats 950000 in
theorem make_rect {β : ℕ → ℝ} (g : Sizes ε H M N Q A K) (l : 2000 ≤ Real.log H)
    (a : ℤ) (b : Cluster M β) (u : Long N α)
    (v : ∀ n, α n ≠ 0 → (2*a.natAbs).Coprime n)
    (t : ∀ n, α n ≠ 0 → ∀ p ∈ r3Primes H, ¬ p ∣ n)
    (e : ∀ m n, β m ≠ 0 → α n ≠ 0 → m*n < H) :
    Rect H M N (site H a) b.toWeight u.toWeight := by
  have j := g.rect
  have f : 1 ≤ Real.log H := by linarith
  refine ⟨⟨j.1,j.2.1,?_,g.mu,j.2.2,b.m,u.m,fun n m hn hm => e m n hm hn,t,
    fun m => (b.cap m).trans (pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) f) _),
    u.cap f 4⟩,g.ml,g.nlo,g.nhi,v,fun n => (u.bound n).trans f⟩
  have t : (H:ℝ) ≤ 10000000*M*N := by exact_mod_cast g.ml
  have v : (0:ℝ) ≤ M*N := by positivity
  linarith only [t,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) l 2) v]

end
end R124.Paper.Moving
end

-- R124Port.MovingShort
section
namespace R124.Paper.Moving
open Finset Filter MeasureTheory Goldbach.Dyadic2k.HighModulus Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open MR BB.Move
open JointTenth.Variance (Scale)
variable {H M N Q R K A k p i : ℕ} {S : Finset ℕ} {x : Shell} {w : Rows}
variable {α : ℕ → ℝ} {ε η : ℝ}

variable {a : ℤ} {q b r : ℕ} {B F : Wang2.Pack.Weight}
variable {u v : ℕ → ℝ}
variable {D c : ℕ} {f : ℕ → ℂ} {β : ℕ → ℝ}

set_option maxHeartbeats 950000 in
def limit (H : ℕ) := ablRoughPrimeBound H

set_option maxHeartbeats 950000 in
theorem cutoff_lt {δ : ℝ} (u : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, (limit H:ℝ) < (H:ℝ)^δ := by
  have z := tendsto_natCast_atTop_atTop (R:=ℝ)
  have t := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp z
  filter_upwards [t.eventually_gt_atTop (1/δ+1),z.eventually_gt_atTop 1] with H v w
  change 1/δ+1 < Real.log (Real.log H) at v
  change 1 < (H:ℝ) at w
  have l := Real.log_pos w
  have b : 1/δ < Real.log (Real.log H)^2 := by nlinarith [one_div_pos.mpr u]
  have s := (div_lt_iff₀ u).mp b
  have q : 0 < Real.log (Real.log H)^2 := (one_div_pos.mpr u).trans b
  refine lt_of_le_of_lt (Nat.floor_le (by unfold ablRoughCutoff;positivity)) ?_
  rw [ablRoughCutoff,Real.rpow_def_of_pos (zero_lt_one.trans w),Real.exp_lt_exp,div_lt_iff₀ q]
  linarith only [mul_lt_mul_of_pos_left s l]

set_option maxHeartbeats 950000 in
theorem cutoff_lower (j : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ N : ℕ, 1 ≤ N → N ≤ H → height (2*N)^j ≤ limit H := by
  have z := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [z.eventually (abl_eventually_logPower_le_roughCutoff j (by positivity : 0 < (4:ℝ)^j)),
    (Real.tendsto_log_atTop.comp z).eventually_ge_atTop 2,eventually_ge_atTop 2]
    with H x l h N p r
  change 2 ≤ Real.log H at l
  have b : (height (2*N):ℝ) ≤ 4*Real.log H := by
    have y : (1:ℝ) ≤ (↑(2*N:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*N by omega)
    have e := Real.log_le_log (zero_lt_one.trans_le y)
      (show (↑(2*N:ℕ):ℝ) ≤ (H:ℝ)^2 by exact_mod_cast (show 2*N ≤ H^2 by nlinarith))
    have a : (height (2*N):ℝ) < 1+Real.log (↑(2*N:ℕ):ℝ) + 1 :=
      Nat.ceil_lt_add_one (by unfold ht;linarith [Real.log_nonneg y])
    rw [Real.log_pow] at e
    norm_num only [Nat.cast_ofNat] at e
    linarith
  apply Nat.le_floor
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) b _).trans
  rw [mul_pow]
  exact x

set_option maxHeartbeats 950000 in
theorem Sizes.limit_le [R6Large H] (h : Sizes ε H M N Q A K)
    (v : (limit H:ℝ) < (H:ℝ)^(0.003:ℝ)) : limit H ≤ N :=
  Nat.cast_le.mp (v.le.trans ((r6_mono (H:=H) h.nlo).trans_eq (r6_log_eq h.np)))

set_option maxHeartbeats 950000 in
def onClass (N D c : ℕ) (a : ℤ) (f : ℕ → ℂ) (n : ℕ) :=
  if n ∈ Ioc N (2*N) then gated (2*a.natAbs) (restrictTo D c f) n else 0

set_option maxHeartbeats 950000 in
structure Short (H N D c i : ℕ) (a : ℤ) (α : ℕ → ℝ) : Prop where
  valid : 0 < D ∧ c ∈ units D
  model : ∃ f : ℕ → ℂ, Shifted N (limit H) i f ∧ ∀ n, (α n:ℂ) = onClass N D c a f n

set_option maxHeartbeats 950000 in
theorem Short.long (h : Short H N D c i a α) : Long N α := by
  obtain ⟨f,z,l⟩ := h.model
  refine ⟨fun n e => ?_,fun n => ?_⟩
  · by_contra r
    exact e (Complex.ofReal_eq_zero.mp ((l n).trans (ite_eq_right r)))
  rw [←Real.norm_eq_abs,←Complex.norm_real,l]
  unfold onClass gated restrictTo
  split_ifs <;> first | exact z.cap n | simp

set_option maxHeartbeats 950000 in
theorem Short.gate (h : Short H N D c i a α) (n : ℕ) (e : α n ≠ 0) :
    (2*a.natAbs).Coprime n := by
  obtain ⟨f,z,l⟩ := h.model
  by_contra r
  apply e
  apply Complex.ofReal_eq_zero.mp
  rw [l n]
  simp only [onClass,gated,ite_eq_right (mt Nat.Coprime.symm r),ite_self]

set_option maxHeartbeats 950000 in
theorem Short.rough (h : Short H N D c i a α) (b : limit H ≤ N)
    (n : ℕ) (e : α n ≠ 0) (p : ℕ) (g : p ∈ r3Primes H) : ¬ p ∣ n := by
  obtain ⟨f,z,l⟩ := h.model
  have w : f n ≠ 0 := by
    intro v
    exact e (Complex.ofReal_eq_zero.mp ((l n).trans (by simp [onClass,gated,restrictTo,v])))
  have v : n ∈ Cut.bulk (2*N) := mem_Ico.mpr (by
    obtain ⟨l,r⟩ := mem_Ioc.mp (h.long.m n e); omega)
  obtain ⟨q,r⟩ := Nat.mem_primesLE.mp g
  exact fun t => (not_lt.mpr q) (z.supp b n v w p r t)

set_option maxHeartbeats 950000 in
theorem Short.filtered [R6Large H] (h : Short H N D c i a α)
    (g : Sizes ε H M N Q A K) (v : Site ε H (site H a)) (s : ∀ b ∈ S, D.Coprime b)
    (w : (D:ℝ) ≤ (H:ℝ)^r6η) (b : limit H ≤ N) (r : height (2*N)^power p ≤ limit H) :
    Filtered H N Q i p S α r6η := by
  obtain ⟨f,z,l⟩ := h.model
  have d := g.fit (R:=A*K) le_rfl (by omega)
  exact ⟨D,c,limit H,2*a.natAbs,f,h.valid.1,h.valid.2,s,width d w,
    Nat.mul_pos (by decide) (Int.natAbs_pos.mpr v.ne),v.gate,b,r,z,fun n hn => (l n).trans (ite_eq_left hn)⟩

end
end R124.Paper.Moving
end

-- R124Port.MovingResult
section
namespace R124.Paper.Moving
open Finset Filter MeasureTheory Goldbach.Dyadic2k.HighModulus Dispersion Moment
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
open MR BB.Move
open JointTenth.Variance (Scale)
variable {H M N Q R K A k p i : ℕ} {S : Finset ℕ} {x : Shell} {w : Rows}
variable {α : ℕ → ℝ} {ε η : ℝ}

variable {a : ℤ} {q b r : ℕ} {B F : Wang2.Pack.Weight}
variable {u v : ℕ → ℝ}
variable {D c : ℕ} {f : ℕ → ℂ} {β : ℕ → ℝ}

set_option maxHeartbeats 950000 in
def cutSum (M N A K : ℕ) (a : ℤ) (u v β α : ℕ → ℝ) (b : ℕ) : ℂ :=
  ∑ d ∈ Ico A (2*A), ∑ l ∈ Ico K (2*K), (u d:ℂ) * v l * sumError M N a β α (b*(d*l))

set_option maxHeartbeats 950000 in
theorem clustered (hg : R124.Paper.Center.PrimitiveGRH) (e : 0 < ε) (e' : ε < 1/10)
    (p i : ℕ) :
    ∀ᶠ j : ℕ in atTop, let H := (2^j:ℕ)
    ∀ a : ℤ, a ≠ 0 → (a.natAbs:ℝ) ≤ (H:ℝ)^(1+0.30*ε:ℝ) →
    ∀ M N Q A K, Sizes ε H M N Q A K → (∃ k : ℕ, A*K = 2^k) →
    ∀ D c : ℕ, (D:ℝ) ≤ (H:ℝ)^r6η → ∀ S : Finset ℕ, S ⊆ Ico Q (2*Q) →
      (∀ b ∈ S, D.Coprime b) → (∀ b ∈ S, a.natAbs.Coprime b) →
    ∀ u v β α : ℕ → ℝ, Block H A a u → Block H K a v → (∀ n, v n ≠ 0 → Squarefree n) →
      Cluster M β → Short H N D c i a α → (∀ m n, β m ≠ 0 → α n ≠ 0 → m*n < H) →
      ∑ b ∈ S, (b.divisors.card:ℝ)^2 * ‖cutSum M N A K a u v β α b‖ ≤
        (H:ℝ)/Real.log H^p := by
  have t := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by decide)
  have lt := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp t
  filter_upwards [physical hg e e' (by norm_num [r6η] : 0 < r6η) (p+1) i,t.eventually_ge_atTop 8,
    t.eventually r6_large,lt.eventually_ge_atTop 2000,t.eventually (cutoff_lt (by norm_num : (0:ℝ)<0.003)),
    t.eventually (cutoff_lower (power (spend (p+1))))] with
    j h j₁ j₂ j₃ j₄ j₅ H a z l M N Q A K g hk D c y J o s m u v β α hu hv hf hβ hα hb
  obtain ⟨k,hk⟩ := hk
  have : R6Large H := j₂
  have hl : 2000 ≤ Real.log H := j₃
  have t₁ := lift_shift e e' j₁ z l
  have t₂ := g.limit_le j₄
  have t₃ := make_rect g hl a hβ hα.long hα.gate (hα.rough t₂) hb
  have t₄ := hα.filtered g t₁ s y t₂ (j₅ N g.np ((Nat.le_mul_of_pos_left N g.mp).trans g.mu))
  let f (b r : ℕ) := (divisorConvolution u v r:ℂ) * sumError M N a β α (b*r)
  let block (R : ℕ) (b : ℕ) := ∑ r ∈ r4Rs H R, f b r
  have step (R : ℕ) (h₁ : A*K ≤ R) (h₂ : R ≤ 2*(A*K)) :
      ∑ b ∈ J, (b.divisors.card:ℝ)^2 * ‖block R b‖ ≤ (H:ℝ)/Real.log H^(p+1) := by
    have hp := g.fit h₁ h₂
    have p₀ := params hp
    have r := family t₁ hp p₀.scale hu hv o m
    refine le_trans (le_of_eq ?_) (h a z l M N _ _ t₃ Q R A K p₀ J _
      r (selected hu hv hf R J) t₄)
    refine sum_congr rfl fun b _ => congrArg (_ * ·) (congrArg (‖·‖) (sum_congr rfl fun r hr => ?_))
    rw [row_eq hr]
    rfl
  have b₁ := step (A*K) le_rfl (by omega)
  have b₂ := step (2*(A*K)) (by omega) le_rfl
  have t : 0 < Real.log H := by linarith
  calc
    _ ≤ ∑ b ∈ J, ((b.divisors.card:ℝ)^2 * ‖block (A*K) b‖ +
        (b.divisors.card:ℝ)^2 * ‖block (2*(A*K)) b‖) := by
      refine sum_le_sum fun b _ => ?_
      have q : cutSum M N A K a u v β α b = block (A*K) b + block (2*(A*K)) b :=
        fold hu hv hk (fun r => sumError M N a β α (b*r))
      rw [q,← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine (add_le_add b₁ b₂).trans ?_
      rw [pow_succ]
      field_simp
      nlinarith [(Nat.cast_nonneg (α:=ℝ) H)]

set_option maxHeartbeats 950000 in
theorem result (hg : R124.Paper.Center.PrimitiveGRH) (e : 0 < ε) (e' : ε < 1/10)
    (p i : ℕ) :
    ∀ᶠ j : ℕ in atTop, let H := (2^j:ℕ)
    ∀ a : ℤ, a ≠ 0 → (a.natAbs:ℝ) ≤ (H:ℝ)^(1+0.30*ε:ℝ) →
    ∀ M N Q A K, Sizes ε H M N Q A K → (∃ k : ℕ, A*K = 2^k) →
    ∀ D c : ℕ, (D:ℝ) ≤ (H:ℝ)^r6η → ∀ S : Finset ℕ, S ⊆ Ico Q (2*Q) →
      (∀ b ∈ S, D.Coprime b) → (∀ b ∈ S, a.natAbs.Coprime b) →
    ∀ u v β α : ℕ → ℝ, Block H A a u → Block H K a v → (∀ n, v n ≠ 0 → Squarefree n) →
      Long M β → Short H N D c i a α → (∀ m n, β m ≠ 0 → α n ≠ 0 → m*n < H) →
      ∑ b ∈ S, (b.divisors.card:ℝ)^2 * ‖cutSum M N A K a u v β α b‖ ≤
        (H:ℝ)/Real.log H^p := by
  filter_upwards [clustered hg e e' p i] with j z H a t l M N Q A K g b D c x J w r y u v β α z₀ z₁ z₂ z₃
  exact z _ t l _ _ _ _ _ g b D c x J w r y u v β α z₀ z₁ z₂ z₃.cluster

end
end R124.Paper.Moving
end

-- R124Port.AdjustedGeometry
section
namespace R124.Paper.Plan
open Finset Filter MeasureTheory Goldbach.Dyadic2k.HighModulus
open scoped Topology Interval Classical ComplexConjugate
noncomputable section
variable {s x y z n q a k l L T : ℝ} {H M N Q A K : ℕ}

set_option maxHeartbeats 1500000 in
structure Ambient (l n : ℝ) : Prop where
  low : 0.999799 ≤ l
  high : l ≤ 0.999801
  ns : 0.003 ≤ n
  nb : n ≤ 0.334

set_option maxHeartbeats 1500000 in
theorem Ambient.pos (h : Ambient l n) : 0 < l := by linarith only [h.low]

set_option maxHeartbeats 1500000 in
structure Budget (n q a k : ℝ) : Prop where
  gap : q + 0.000009 ≤ n
  total : n+a+k+r6ι ≤ 0.598
  diag : 2*(n+a+k+r6ι)-1+0.00015+0.60*r6η ≤ k
  dual : k+(n-q)/2+0.675*r6η ≤ 0.24694

set_option maxHeartbeats 1500000 in
def Near (l x q : ℝ) := |q-l*x| ≤ 0.000001

set_option maxHeartbeats 1500000 in
theorem budget (h : Ambient l n) (x₀ : (1:ℝ)/2+s/4 ≤ v s)
    (m : 0.49999 ≤ y+z+s)
    (d : l*y ≤ n-0.000012) (u : l*z ≤ l*(v s-s)-n+0.000012)
    (b : Near l y q) (p : Near l z a) (r : Near l s k) :
    Budget n q a k := by
  have h₁ := (abs_le.mp b)
  have h₂ := (abs_le.mp p)
  have h₃ := (abs_le.mp r)
  have ht := mul_le_mul_of_nonneg_left (peak s) h.pos.le
  have hb := mul_le_mul_of_nonneg_left (caps s).1 h.pos.le
  have hd := mul_le_mul_of_nonneg_left (margin x₀).2.2 h.pos.le
  have hl := mul_le_mul_of_nonneg_left m h.pos.le
  constructor
  · linarith only [d,h₁.2]
  · norm_num [r6ι]
    linarith only [ht,u,h₂.2,h₃.2,h.high]
  · norm_num [r6ι,r6η]
    linarith only [hb,u,h₂.2,h₃.2,h.high]
  · norm_num [r6η]
    linarith only [h₃.2,h₁.1,u,hd,hl,h.high]

set_option maxHeartbeats 1500000 in
theorem Budget.sizes {l : ℝ} (h : Ambient l (r6Log H N))
    (g : Budget (r6Log H N) (r6Log H Q) (r6Log H A) (r6Log H K))
    (np : 0 < N) (qp : 0 < Q) (ap : 0 < A) (kp : 0 < K)
    (ml : H ≤ 10000000*M*N) (mu : M*N ≤ H) :
    Moving.Sizes r6η H M N Q A K :=
  ⟨np,qp,ap,kp,ml,mu,h.ns,h.nb,g.gap,g.total,g.diag,g.dual⟩

set_option maxHeartbeats 1500000 in
theorem allocate (h : Ambient l n) (x₀ : (1:ℝ)/2+s/4 ≤ v s)
    (w : List ℝ) (u : Switch.Fits w (v s-s)) (m : 0.49999 ≤ w.sum+s) :
    ∃ Y Z : List ℝ, w.Perm (Y++Z) ∧
    ∀ q a k, Near l Y.sum q → Near l Z.sum a → Near l s k → Budget n q a k := by
  let c := (n-0.000012)/l
  have p : 0 ≤ c := div_nonneg (by linarith only [h.ns]) h.pos.le
  have j : c ≤ 0.3355 := (div_le_iff₀ h.pos).mpr (by linarith only [h.low,h.nb])
  have t := j.trans (margin x₀).2.1
  obtain ⟨Y,Z,e,b₁,b₂⟩ := Switch.allocate w c (v s-s-c) p (sub_nonneg.mpr t)
    (by rwa [add_sub_cancel])
  rw [e.sum_eq,List.sum_append] at m
  have z : l*c = n-0.000012 := mul_div_cancel₀ _ h.pos.ne'
  refine ⟨Y,Z,e,fun _ _ _ => budget h x₀ m ?_ ?_⟩
  · exact (mul_le_mul_of_nonneg_left b₁ h.pos.le).trans_eq z
  linarith only [mul_le_mul_of_nonneg_left b₂ h.pos.le,z]

end
end R124.Paper.Plan
end

-- R124Port.PlacingBudget
section
namespace R124.Paper.Narrow.Placement
open Finset Filter Curve Curve.Grid Gauge Sift Sift.Cube
open Marked PrimeTransfer Center Local Density High Companion
open scoped Topology Classical
noncomputable section
variable {N p q l z : ℕ} {A B C K : Point} {α ξ R t y : ℝ} {k : Bool}
variable {T : Sample} {f g : Signal}
open Goldbach.Dyadic2k.HighModulus
variable {H M U Q D L : ℕ} {lam n : ℝ}

set_option maxHeartbeats 1600000 in
def Admissible (N : ℕ) (A : Point) : Prop :=
  ∀ lam n, Plan.Ambient lam n → ∃ B C K, Parts A B C K ∧ #K ≤ 2 ∧
    ∀ q a k, Plan.Near lam (exponent N B) q → Plan.Near lam (exponent N C) a →
      Plan.Near lam (exponent N K) k → Plan.Budget n q a k

set_option maxHeartbeats 1600000 in
theorem visits_admissible (r : α ≤ 1/1000000) (g : Visits T α A) : Admissible T.N A := by
  intro lam n h
  let d := (n-0.000012)/lam
  have p : 0 ≤ d := div_nonneg (by linarith only [h.ns]) h.pos.le
  have u : d ≤ 0.3355 := (div_le_iff₀ h.pos).mpr (by linarith only [h.nb,h.low])
  obtain ⟨_,v,R,_,b⟩ := g
  obtain ⟨B,C,K,t⟩ := b d p u
  have e : lam*d = n-0.000012 := mul_div_cancel₀ _ h.pos.ne'
  have z := mul_le_mul_of_nonneg_left t.right h.pos.le
  have m := mul_le_mul_of_nonneg_left t.left h.pos.le
  exact ⟨B,C,K,t.toParts,t.size,fun _ _ _ => Plan.budget h t.min
    (by linarith only [t.toParts.sum T.N,v.2.1,r]) (by linarith only [m,e])
    (by linarith only [z,e])⟩

set_option maxHeartbeats 1600000 in
def equipped (N : ℕ) (g : Signal) : Signal :=
  fun k A => if Admissible N A then g k A else 0

set_option maxHeartbeats 1600000 in
theorem complete (T : Sample) (f : Signal) (r : α ≤ 1/1000000) :
    Agrees T α f (equipped T.N f) :=
  fun _ _ h => (ite_eq_left (visits_admissible r h)).symm

set_option maxHeartbeats 1600000 in
theorem every_prime (T : Sample) (f : Signal) (r : α ≤ 1/1000000) (x : T.ξ ≤ η) :
    primeBlocks T (window T.N α f) =
    primeBlocks T (window T.N α (equipped T.N f)) := (complete T f r).prime x

set_option maxHeartbeats 1600000 in
theorem every_square (T : Sample) (f : Signal) (r : α ≤ 1/1000000) (x : T.ξ ≤ η)
    (a : y ≤ Adapt.mu) :
    squareBlocks T y (window T.N α f) =
    squareBlocks T y (window T.N α (equipped T.N f)) := (complete T f r).square x a

set_option maxHeartbeats 1600000 in
def ratio (N H : ℕ) := Plan.scale * Real.log N / Real.log H

set_option maxHeartbeats 1600000 in
theorem log_eq {N d : ℕ} (x : 1 < N) (w : Euler.sound A) (h : d = Euler.pack A) :
    r6Log H d = ratio N H * exponent N A := by
  have p := Real.log_pos (by exact_mod_cast x : 1 < (N:ℝ))
  have b := mul_pos Plan.scale_pos p
  rw [h,r6Log,Sift.log_pack w,exponent,ratio]
  unfold loc
  rw [←sum_div]
  field_simp
  rw [mul_div_mul_right _ _ Plan.scale_pos.ne']

end
end R124.Paper.Narrow.Placement
end

-- R124Port.PlacingScale
section
namespace R124.Paper.Narrow.Placement
open Finset Filter Curve Curve.Grid Gauge Sift Sift.Cube
open Marked PrimeTransfer Center Local Density High Companion
open scoped Topology Classical
noncomputable section
variable {N p q l z : ℕ} {A B C K : Point} {α ξ R t y : ℝ} {k : Bool}
variable {T : Sample} {f g : Signal}
open Goldbach.Dyadic2k.HighModulus
variable {H M U Q D L : ℕ} {lam n : ℝ}

set_option maxHeartbeats 1600000 in
structure Close (N H : ℕ) : Prop where
  big : 1 < N
  large : 1 < H
  lo : 0.9999999 * Real.log H ≤ Real.log N
  hi : Real.log N ≤ 1.0000001 * Real.log H
  thin : Real.log 2 ≤ 0.00000001 * Real.log H

set_option maxHeartbeats 1600000 in
theorem Close.pos (h : Close N H) : 0 < Real.log H :=
  Real.log_pos (by exact_mod_cast h.large)

set_option maxHeartbeats 1600000 in
theorem Close.ambient (h : Close N H) (l : 0.003 ≤ n) (u : n ≤ 0.334) :
    Plan.Ambient (ratio N H) n := by
  refine ⟨(le_div_iff₀ h.pos).mpr ?_, (div_le_iff₀ h.pos).mpr ?_,l,u⟩ <;>
    unfold Plan.scale <;> linarith only [h.lo,h.hi,h.pos]

set_option maxHeartbeats 1600000 in
theorem Close.shift (h : Close N H) :
    (N:ℝ) ≤ (H:ℝ)^(1+0.30*r6η:ℝ) := by
  have u : (0:ℝ) < H := by exact_mod_cast lt_trans Nat.one_pos h.large
  have v : (0:ℝ) < N := by exact_mod_cast lt_trans Nat.one_pos h.big
  rw [Real.rpow_def_of_pos u,← Real.log_le_log_iff v (Real.exp_pos _),Real.log_exp]
  norm_num [r6η];linarith only [h.hi,h.pos]

set_option maxHeartbeats 1600000 in
theorem Close.expand {d e q : ℕ} (h : Close N H) (dp : 0 < d) (p : 0 < e)
    (u : (e:ℝ) ≤ (N:ℝ)^(0.0000004:ℝ)) (r : d*e ∈ Ico q (2*q)) :
    |r6Log H q-r6Log H d| ≤ 0.0000005 := by
  have v := mem_Ico.mp r
  have b : 0 < q := by omega
  have n : (0:ℝ) < N := by exact_mod_cast lt_trans Nat.one_pos h.big
  have x := Real.log_le_log (by positivity : 0 < (e:ℝ)) u
  rw [Real.log_rpow n] at x
  have y := Real.log_le_log (by positivity : 0 < (q:ℝ))
    (show (q:ℝ) ≤ (d:ℝ)*e by exact_mod_cast v.1)
  have z := Real.log_le_log (by positivity : 0 < (d:ℝ))
    (show (d:ℝ) ≤ 2*q by exact_mod_cast (Nat.le_mul_of_pos_right d p).trans v.2.le)
  rw [Real.log_mul (by positivity) (by positivity)] at y z
  rw [r6Log,r6Log,←sub_div,abs_div,abs_of_pos h.pos,div_le_iff₀ h.pos,abs_le]
  constructor <;> linarith only [h.thin,h.hi,h.pos,x,y,z]

set_option maxHeartbeats 1600000 in
theorem Close.bucket {d e q : ℕ} {s : ℝ} (h : Close N H) (dp : 0 < d) (p : 0 < e)
    (u : (e:ℝ) ≤ (N:ℝ)^(0.0000004:ℝ)) (r : d*e ∈ Ico q (2*q))
    (w : |r6Log H d - ratio N H*s| ≤ 0.0000005) :
    Plan.Near (ratio N H) s (r6Log H q) := by
  unfold Plan.Near
  exact (abs_sub_le _ (r6Log H d) _).trans
    ((add_le_add (h.expand dp p u r) w).trans (by norm_num))

set_option maxHeartbeats 1600000 in
theorem Close.bin {d q : ℕ} {s : ℝ} (h : Close N H) (dp : 0 < d)
    (r : d ∈ Ico q (2*q)) (w : |r6Log H d - ratio N H*s| ≤ 0.0000005) :
    Plan.Near (ratio N H) s (r6Log H q) :=
  h.bucket (e:=1) dp Nat.one_pos (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast h.big.le) (by norm_num)) (by simpa using r) w

end
end R124.Paper.Narrow.Placement
end
