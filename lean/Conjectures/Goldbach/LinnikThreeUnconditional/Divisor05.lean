import Conjectures.Goldbach.LinnikThreeUnconditional.Divisor04
import Conjectures.Goldbach.LinnikThreeUnconditional.Divisor02
import Conjectures.Goldbach.LinnikThreeUnconditional.Waves09
import Conjectures.Goldbach.LinnikThreeUnconditional.Waves11

-- R124Port.PlacingSupport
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
variable {G P : Point} {a : ℤ} {I J S : Finset ℕ} {x : ℕ → ℝ}

set_option maxHeartbeats 1600000 in
def large (N d : ℕ) (ξ : ℝ) := band N d ξ Adapt.mu
set_option maxHeartbeats 1600000 in
def small (N d : ℕ) (ξ : ℝ) := Sift.eligible ((N:ℝ)^(Plan.scale*ξ)) d

variable {d : ℕ}

set_option maxHeartbeats 1600000 in
theorem bands_disjoint (z : 1 < N) (d : ℕ) (ξ : ℝ) :
    Disjoint (large N d ξ) (small N d ξ) := by
  refine disjoint_left.mpr (fun p h i => ?_)
  exact (((mem_band z).mp h).2.2.1).not_ge ((eligible_iff z p d ξ).mp i).2.2

set_option maxHeartbeats 1600000 in
theorem large_prime (z : 1 < N) (b : B ⊆ large N d ξ) :
    Euler.sound B ∧ W.Coprime (Euler.pack B) ∧ d.Coprime (Euler.pack B) := by
  have h (p) (hp : p ∈ B) := (mem_band z).mp (b hp)
  have t : (W*d).Coprime (Euler.pack B) :=
    Nat.Coprime.prod_right (fun p v => ((h p v).1.coprime_iff_not_dvd.mpr (h p v).2.1).symm)
  exact ⟨fun p v => (h p v).1,Nat.coprime_mul_iff_left.mp t⟩

set_option maxHeartbeats 1600000 in
theorem small_prime (z : 1 < N) (b : B ⊆ small N d ξ) :
    Euler.sound B ∧ W.Coprime (Euler.pack B) ∧ d.Coprime (Euler.pack B) := by
  have h (p) (hp : p ∈ B) := (eligible_iff z p d ξ).mp (b hp)
  have t : (W*d).Coprime (Euler.pack B) :=
    Nat.Coprime.prod_right (fun p v => ((h p v).1.coprime_iff_not_dvd.mpr (h p v).2.1).symm)
  exact ⟨fun p v => (h p v).1,Nat.coprime_mul_iff_left.mp t⟩

set_option maxHeartbeats 1600000 in
structure Scale (N H : ℕ) (ξ : ℝ)  : Prop extends Close N H where
  cutoff : (Moving.limit H:ℝ) ≤ (N:ℝ)^(Plan.scale*ξ)
  two : 2 ≤ Moving.limit H

set_option maxHeartbeats 1600000 in
theorem Scale.excludes (z : Scale N H ξ) (b : B ⊆ large N d ξ) (p : ℕ)
    (v : p ∈ r3Primes H) : ¬p ∣ Euler.pack B := by
  obtain ⟨u,t⟩ := Nat.mem_primesLE.mp v
  have e : p ∉ B := by
    intro y
    have w : (p:ℝ) ≤ Moving.limit H := by exact_mod_cast (show p ≤ Moving.limit H from u)
    exact ((mem_band z.big).mp (b y)).2.2.1.not_ge ((loc_le z.big t _).mpr (w.trans z.cutoff))
  exact t.coprime_iff_not_dvd.mp ((large_prime z.big b).1.coprime t e)

set_option maxHeartbeats 1600000 in
def Segment (P : Point) (q n : ℕ) : Prop :=
  n ∈ Ico q (2*q) ∧ ∃ B ⊆ P, Euler.pack B = n

set_option maxHeartbeats 1600000 in
theorem block (z : Scale N H ξ) (m : ∀ n, |x n| ≤ 1)
    (v : ∀ n, x n ≠ 0 → Segment (large N a.natAbs ξ) D n) :
    Moving.Block H D a x ∧ ∀ n, x n ≠ 0 → Squarefree n := by
  have r {n} (t : x n ≠ 0) : a.natAbs.Coprime n ∧ Squarefree n ∧
      ∀ p ∈ r3Primes H, ¬p ∣ n := by
    obtain ⟨B,b,rfl⟩ := (v _ t).2
    have j := large_prime z.big b
    exact ⟨j.2.2,j.1.sq,z.excludes b⟩
  have d : 2 ∈ r3Primes H := Nat.mem_primesLE.mpr ⟨z.two,Nat.prime_two⟩
  exact ⟨⟨m,fun _ t => mem_Ico.mp (v _ t).1,
    fun _ t => Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr ((r t).2.2 2 d)),
    fun _ t => (r t).1,fun _ t => (r t).2.2⟩,fun _ t => (r t).2.1⟩

end
end R124.Paper.Narrow.Placement
end

-- R124Port.SmallEncode
section
namespace R124.Paper.Narrow.Lcm
open Finset Filter Curve Curve.Grid Gauge Sift Sift.Cube
open Marked PrimeTransfer Center Local Density High Companion
open scoped Topology Classical
noncomputable section
open Euler
variable {P Q A B G : Point} {D t : ℝ} {w : ℕ → ℝ} {u : Point → ℝ} {k : Bool}

set_option maxHeartbeats 1600000 in
abbrev Token := Point × Point × Point
set_option maxHeartbeats 1600000 in
def covered (x : Token) := x.1 ∪ (x.2.1 ∪ x.2.2)
set_option maxHeartbeats 1600000 in
def bit (A Q : Point) := decide (Q ⊆ A)
set_option maxHeartbeats 1600000 in
def encodeBits (x : Token) :=
  (Euler.pack (x.2.1 \ x.1),Euler.pack (x.2.2 \ x.1),bit x.2.1 x.1,bit x.2.2 x.1)

set_option maxHeartbeats 1600000 in
theorem decode (a : #Q ≤ 1) : A = (A \ Q) ∪ if bit A Q then Q else ∅ := by
  by_cases s : Q ⊆ A
  · rw [bit,ite_eq_left (by simpa using s)]
    have l := sdiff_union_inter A Q
    rwa [inter_eq_right.mpr s,eq_comm] at l
  rw [bit,ite_eq_right (by simpa using s),union_empty]
  have w : Disjoint A Q := by
    refine disjoint_left.mpr (fun i hi hq => s ?_)
    intro p hp
    exact (card_le_one.mp a _ hq _ hp) ▸ hi
  exact (sdiff_eq_self_of_disjoint w).symm

set_option maxHeartbeats 1600000 in
theorem restore {x : Token} :
    x.1 = covered x \ ((x.2.1 \ x.1) ∪ (x.2.2 \ x.1)) := by
  ext i
  simp [covered]
  tauto

set_option maxHeartbeats 1600000 in
theorem inject {x y : Token} (f : sound (covered x)) (g : sound (covered y))
    (a : #x.1 ≤ 1) (h : covered x = covered y) (v : encodeBits x = encodeBits y) : x = y := by
  simp only [encodeBits,Prod.mk.injEq] at v
  obtain ⟨b,c,i,j⟩ := v
  have r {z : Token} (u : sound (covered z)) :
      sound (z.2.1 \ z.1) ∧ sound (z.2.2 \ z.1) :=
    ⟨u.sub (fun _ t => mem_union.mpr (.inr (mem_union.mpr (.inl (mem_sdiff.mp t).1)))),
     u.sub (fun _ t => mem_union.mpr (.inr (mem_union.mpr (.inr (mem_sdiff.mp t).1))))⟩
  have b₀ := congrArg Nat.primeFactors b
  have c₀ := congrArg Nat.primeFactors c
  rw [(r f).1.factors,(r g).1.factors] at b₀
  rw [(r f).2.factors,(r g).2.factors] at c₀
  have q : x.1 = y.1 := by
    calc
      _ = _ := restore (x:=x)
      _ = _ := by rw [h,b₀,c₀];exact (restore (x:=y)).symm
  have a' : #y.1 ≤ 1 := q ▸ a
  refine Prod.ext q (Prod.ext ?_ ?_)
  · exact (decode (A:=x.2.1) a).trans ((by rw [b₀,i,q] : _ =
       (y.2.1 \ y.1) ∪ if bit y.2.1 y.1 then y.1 else ∅).trans (decode a').symm)
  exact (decode (A:=x.2.2) a).trans ((by rw [c₀,j,q] : _ =
      (y.2.2 \ y.1) ∪ if bit y.2.2 y.1 then y.1 else ∅).trans (decode a').symm)

end
end R124.Paper.Narrow.Lcm
end

-- R124Port.SmallFibers
section
namespace R124.Paper.Narrow.Lcm
open Finset Filter Curve Curve.Grid Gauge Sift Sift.Cube
open Marked PrimeTransfer Center Local Density High Companion
open scoped Topology Classical
noncomputable section
open Euler
variable {P Q A B G : Point} {D t : ℝ} {w : ℕ → ℝ} {u : Point → ℝ} {k : Bool}

set_option maxHeartbeats 1600000 in
def choices (P : Point) := insert (∅ : Point) (P.image (fun p => ({p} : Point)))
set_option maxHeartbeats 1600000 in
def tokens (P : Point) (w : ℕ → ℝ) : Finset Token :=
  choices P ×ˢ support P w ×ˢ support P w
set_option maxHeartbeats 1600000 in
def pool (P : Point) (w : ℕ → ℝ) := (tokens P w).image covered
set_option maxHeartbeats 1600000 in
def fibers (P : Point) (w : ℕ → ℝ) (G : Point) :=
  (tokens P w).filter (fun x => covered x = G)

set_option maxHeartbeats 1600000 in
theorem unpack {x : Token} (b : x ∈ tokens P w) :
    x.1 ⊆ P ∧ #x.1 ≤ 1 ∧ x.2.1 ∈ support P w ∧ x.2.2 ∈ support P w := by
  obtain ⟨j,i⟩ := mem_product.mp b
  refine ⟨?_,?_,mem_product.mp i⟩
  · rcases mem_insert.mp j with m|m
    · rw [m];exact empty_subset _
    obtain ⟨p,h,e⟩ := mem_image.mp m
    rw [←e]
    exact singleton_subset_iff.mpr h
  rcases mem_insert.mp j with m|m
  · simp [m]
  obtain ⟨p,_,e⟩ := mem_image.mp m
  simp [←e]

set_option maxHeartbeats 1600000 in
theorem subset {x : Token} (b : x ∈ tokens P w) : covered x ⊆ P := by
  obtain ⟨i,_,j,l⟩ := unpack b
  exact union_subset i (union_subset (mem_powerset.mp (mem_filter.mp j).1)
    (mem_powerset.mp (mem_filter.mp l).1))

set_option maxHeartbeats 1600000 in
theorem marker (r : Tiny P D t) (b : G ∈ pool P (Sift.cost D)) :
    G ⊆ P ∧ (Euler.pack G:ℝ) ≤ D^3 := by
  obtain ⟨x,j,rfl⟩ := mem_image.mp b
  obtain ⟨i,h,q,y⟩ := unpack j
  exact r.triple i h q y

set_option maxHeartbeats 1600000 in
theorem mask {E : Point} (g : sound G) (h : E ⊆ G) :
    Euler.pack E ∈ (Euler.pack G).divisors := by
  refine Nat.mem_divisors.mpr ⟨(pack_dvd_iff (g.sub h)).mpr ?_,g.pos.ne'⟩
  intro p hp
  exact (pack_dvd_iff g).mp (dvd_refl _) p (h hp)

set_option maxHeartbeats 1600000 in
theorem card_bound (g : sound G) (P : Point) (w : ℕ → ℝ) :
    #(fibers P w G) ≤ 4 * (#(Euler.pack G).divisors)^2 := by
  let J := (Euler.pack G).divisors
  let S := J ×ˢ J ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset Bool)
  have j : #S = 4 * (#(Euler.pack G).divisors)^2 := by
    simp only [S,J,card_product,card_univ,Fintype.card_bool];ring
  rw [←j]
  refine card_le_card_of_injOn encodeBits ?_ ?_
  · intro x hx
    have v := (mem_filter.mp hx).2
    refine mem_product.mpr ⟨mask g ?_,mem_product.mpr ⟨mask g ?_,mem_product.mpr
      ⟨mem_univ _,mem_univ _⟩⟩⟩
    · rw [←v];exact fun i h => mem_union.mpr (.inr (mem_union.mpr (.inl (mem_sdiff.mp h).1)))
    rw [←v];exact fun i h => mem_union.mpr (.inr (mem_union.mpr (.inr (mem_sdiff.mp h).1)))
  intro x hx y hy t
  obtain ⟨b,v⟩ := mem_filter.mp hx
  have i := (mem_filter.mp hy).2
  exact inject (v.symm ▸ g) (i.symm ▸ g) (unpack b).2.1 (v.trans i.symm) t

end
end R124.Paper.Narrow.Lcm
end

-- R124Port.SmallReindex
section
namespace R124.Paper.Narrow.Lcm
open Finset Filter Curve Curve.Grid Gauge Sift Sift.Cube
open Marked PrimeTransfer Center Local Density High Companion
open scoped Topology Classical
noncomputable section
open Euler
variable {P Q A B G : Point} {D t : ℝ} {w : ℕ → ℝ} {u : Point → ℝ} {k : Bool}

set_option maxHeartbeats 1600000 in
def coef (k : Bool) (t : ℝ) (Q : Point) : ℝ :=
  if k then if Q = ∅ then 1 / (1-2*t) else 0 else if Q = ∅ then -1 else 1

set_option maxHeartbeats 1600000 in
def atom (u : Point → ℝ) (k : Bool) (t : ℝ) (x : Token) :=
  coef k t x.1 * (u x.2.1 * u x.2.2)

set_option maxHeartbeats 1600000 in
def row (P : Point) (w : ℕ → ℝ) (u : Point → ℝ) (k : Bool) (t : ℝ) (G : Point) :=
  ∑ x ∈ fibers P w G, atom u k t x

set_option maxHeartbeats 1600000 in
theorem coef_le (v : t ≤ 1/4) (k : Bool) (Q : Point) : |coef k t Q| ≤ 2 := by
  have p : 0 < 1-2*t := by linarith
  unfold coef;split_ifs <;> norm_num
  rw [abs_of_pos (by positivity),← one_div,div_le_iff₀ p]
  linarith

set_option maxHeartbeats 1600000 in
theorem cost (v : t ≤ 1/4) (b : ∀ B ∈ support P w, |u B| ≤ 1) (k : Bool)
    (g : sound G) :
    |row P w u k t G| ≤ 8 * (#(Euler.pack G).divisors : ℝ)^2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have r (x) (a : x ∈ fibers P w G) : |atom u k t x| ≤ 2 := by
    obtain ⟨_,_,i,j⟩ := unpack (mem_filter.mp a).1
    rw [atom,abs_mul,abs_mul]
    exact (mul_le_mul (coef_le v _ _)
      (mul_le_mul (b _ i) (b _ j) (abs_nonneg _) zero_le_one)
      (by positivity) (by norm_num)).trans (by norm_num)
  refine (sum_le_card_nsmul _ _ _ r).trans ?_
  rw [nsmul_eq_mul]
  have z : (#(fibers P w G):ℝ) ≤ 4 * (#(Euler.pack G).divisors:ℝ)^2 := by
    exact_mod_cast card_bound g P w
  linarith only [z]

set_option maxHeartbeats 1600000 in
theorem choice_sum (P : Point) (Z : Point → ℝ) (k : Bool) (t : ℝ) :
    (∑ Q ∈ choices P, coef k t Q * Z Q) =
      if k then Z ∅ / (1-2*t) else (∑ p ∈ P, Z {p}) - Z ∅ := by
  have n : (∅ : Point) ∉ P.image (fun p => ({p} : Point)) := by simp
  rw [choices,sum_insert n,sum_image (by intro i _ j _;simp)]
  cases k <;> simp [coef] <;> ring

set_option maxHeartbeats 1600000 in
theorem expand (P : Point) (w : ℕ → ℝ) (u v : Point → ℝ) (t : ℝ) (k : Bool) :
    applyWeights P w u v t k =
      ∑ G ∈ pool P w, row P w u k t G * v G := by
  have h : ∀ x ∈ tokens P w, covered x ∈ pool P w :=
    fun x z => mem_image_of_mem covered z
  rw [show (∑ G ∈ pool P w, row P w u k t G * v G) =
      ∑ x ∈ tokens P w, atom u k t x * v (covered x) by
    rw [←sum_fiberwise_of_maps_to h]
    refine sum_congr rfl (fun G _ => ?_)
    rw [row,sum_mul]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]]
  rw [applyWeights,←choice_sum,tokens,sum_product]
  refine sum_congr rfl (fun Q _ => ?_)
  simp only [sum_product,Density.evaluate,mul_sum,atom,covered,mul_assoc]

end
end R124.Paper.Narrow.Lcm
end

-- R124Port.PlacingProducts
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
variable {G P : Point} {a : ℤ} {I J S : Finset ℕ} {x : ℕ → ℝ}

variable {d : ℕ} {Y : Finset Point} {V : Finset Point}

set_option maxHeartbeats 1600000 in
def first (p : Point × Point) := Euler.pack p.1 * Euler.pack p.2

set_option maxHeartbeats 1600000 in
theorem pack_unique (s : Euler.sound A) (t : Euler.sound B) (e : Euler.pack A = Euler.pack B) :
    A = B := by rw [←s.factors,e,t.factors]

set_option maxHeartbeats 1600000 in
theorem first_inj (z : 1 < N) (u : ∀ B ∈ Y, B ⊆ large N d ξ)
    (v : ∀ G ∈ V, G ⊆ small N d ξ) : Set.InjOn first ↑(Y ×ˢ V) := by
  rintro ⟨B,G⟩ t ⟨B',G'⟩ t' e
  obtain ⟨j,r⟩ := mem_product.mp t
  obtain ⟨j',r'⟩ := mem_product.mp t'
  have D := bands_disjoint z d ξ
  have eq : B ∪ G = B' ∪ G' := by
    refine pack_unique ((large_prime z (u _ j)).1.union (small_prime z (v _ r)).1)
      ((large_prime z (u _ j')).1.union (small_prime z (v _ r')).1) ?_
    rw [Euler.pack_union (D.mono (u _ j) (v _ r)),Euler.pack_union (D.mono (u _ j') (v _ r'))]
    exact e
  have left {A C : Point} (m : A ⊆ large N d ξ) (n : C ⊆ small N d ξ) :
      (A ∪ C) ∩ large N d ξ = A := by
    rw [union_inter_distrib_right,inter_eq_left.mpr m,
      disjoint_iff_inter_eq_empty.mp (D.symm.mono_left n),union_empty]
  have right {A C : Point} (m : A ⊆ large N d ξ) (n : C ⊆ small N d ξ) :
      (A ∪ C) ∩ small N d ξ = C := by
    rw [union_inter_distrib_right,inter_eq_left.mpr n,
      disjoint_iff_inter_eq_empty.mp (D.mono_left m),empty_union]
  refine Prod.ext ?_ ?_
  · exact (left (u _ j) (v _ r)).symm.trans
      ((congrArg (· ∩ large N d ξ) eq).trans (left (u _ j') (v _ r')))
  exact (right (u _ j) (v _ r)).symm.trans
    ((congrArg (· ∩ small N d ξ) eq).trans (right (u _ j') (v _ r')))

set_option maxHeartbeats 1600000 in
theorem first_units (z : 1 < N) (u : B ⊆ large N d ξ) (v : G ⊆ small N d ξ) :
    W.Coprime (first (B,G)) ∧ d.Coprime (first (B,G)) := by
  obtain ⟨_,p,q⟩ := large_prime z u
  obtain ⟨_,i,j⟩ := small_prime z v
  exact ⟨p.mul_right i,q.mul_right j⟩

set_option maxHeartbeats 1600000 in
theorem boost {D t : ℝ} {x : Point → ℝ} (h : Tiny P D t) (y : tail t ≤ 1/4)
    (w : ∀ A ∈ support P (Sift.cost D), |x A| ≤ 1)
    (e : G ∈ Lcm.pool P (Sift.cost D)) (r : Euler.sound B) (k : Bool) :
    |Lcm.row P (Sift.cost D) x k (tail t) G| ≤ 8 * (#(first (B,G)).divisors:ℝ)^2 := by
  have g := h.primes.sub (Lcm.marker h e).1
  have p := Nat.mul_pos r.pos g.pos
  refine (Lcm.cost y w k g).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (card_le_card
      (Nat.divisors_subset_of_dvd p.ne' (dvd_mul_left _ _)))) _) (by norm_num)

end
end R124.Paper.Narrow.Placement
end

-- R124Port.PlacingPush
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
variable {G P : Point} {a : ℤ} {I J S : Finset ℕ} {x : ℕ → ℝ}
variable {Y Z V J₁ J₂ J₃ : Finset Point} {u v : Point → ℝ} {β γ : ℕ → ℝ} {p₀ i : ℕ}

set_option maxHeartbeats 1600000 in
def rowFn (Y : Finset Point) (u : Point → ℝ) (n : ℕ) : ℝ :=
  if n ∈ Y.image Euler.pack then u n.primeFactors else 0

set_option maxHeartbeats 1600000 in
theorem row_at (z : 1 < N) (h : ∀ B ∈ Y, B ⊆ large N a.natAbs ξ) (e : B ∈ Y) :
    rowFn Y u (Euler.pack B) = u B := by
  rw [rowFn,ite_eq_left (mem_image_of_mem _ e),(large_prime z (h _ e)).1.factors]

set_option maxHeartbeats 1600000 in
structure Box (N : ℕ) (a : ℤ) (ξ : ℝ) (D : ℕ) (Y : Finset Point) : Prop where
  sub : ∀ B ∈ Y, B ⊆ large N a.natAbs ξ
  bound : ∀ B ∈ Y, Euler.pack B ∈ Ico D (2*D)

set_option maxHeartbeats 1600000 in
theorem Box.inj (z : Box N a ξ D Y) (b : 1 < N) : Set.InjOn Euler.pack ↑Y :=
  fun _ y _ v => pack_unique (large_prime b (z.sub _ y)).1 (large_prime b (z.sub _ v)).1

set_option maxHeartbeats 1600000 in
theorem Box.block (c : Scale N H ξ) (b : Box N a ξ D Y) (h : ∀ B ∈ Y, |u B| ≤ 1) :
    Moving.Block H D a (rowFn Y u) ∧ ∀ n, rowFn Y u n ≠ 0 → Squarefree n := by
  apply Placement.block c
  · intro n
    by_cases x : n ∈ Y.image Euler.pack
    · obtain ⟨B,y,rfl⟩ := mem_image.mp x
      rw [row_at c.big b.sub y]
      exact h _ y
    simp [rowFn,x]
  intro n r
  have x : n ∈ Y.image Euler.pack := by
    by_contra w
    exact r (ite_eq_right w)
  obtain ⟨B,y,rfl⟩ := mem_image.mp x
  exact ⟨b.bound _ y,B,b.sub _ y,rfl⟩

set_option maxHeartbeats 1600000 in
theorem Box.push {F : ℕ → ℂ} (b : Box N a ξ D Y) (z : 1 < N) (u : Point → ℝ) :
    (∑ n ∈ Ico D (2*D), (rowFn Y u n:ℂ)*F n) =
      ∑ B ∈ Y, (u B:ℂ)*F (Euler.pack B) := by
  have s : Y.image Euler.pack ⊆ Ico D (2*D) := by
    intro n r
    obtain ⟨B,y,rfl⟩ := mem_image.mp r
    exact b.bound _ y
  rw [←sum_subset s (fun n _ j => by simp [rowFn,j]),sum_image (b.inj z)]
  exact sum_congr rfl (fun B y => by rw [row_at z b.sub y])

set_option maxHeartbeats 1600000 in
def duo (Y Z : Finset Point) (u v : Point → ℝ) (E : ℕ → ℂ) (b : ℕ) :=
  ∑ C ∈ Y, ∑ K ∈ Z, (u C:ℂ) * (v K:ℂ) * E (b*(Euler.pack C*Euler.pack K))

set_option maxHeartbeats 1600000 in
theorem duo_eq (z : 1 < N) (d : Box N a ξ D Y) (l : Box N a ξ L Z)
    (u v : Point → ℝ) (b M U : ℕ) (β γ : ℕ → ℝ) :
    Moving.cutSum M U D L a (rowFn Y u) (rowFn Z v) β γ b =
    duo Y Z u v (Moving.sumError M U a β γ) b := by
  unfold Moving.cutSum duo
  simp_rw [mul_assoc,←mul_sum]
  rw [d.push z]
  exact sum_congr rfl (fun C _ => by rw [l.push z])

end
end R124.Paper.Narrow.Placement
end

-- R124Port.PlacingNorm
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
variable {G P : Point} {a : ℤ} {I J S : Finset ℕ} {x : ℕ → ℝ}
variable {Y Z V J₁ J₂ J₃ : Finset Point} {u v : Point → ℝ} {β γ : ℕ → ℝ} {p₀ i : ℕ}

set_option maxHeartbeats 1600000 in
def gate (Q : ℕ) (Y V : Finset Point) := (Y ×ˢ V).filter (fun p => first p ∈ Ico Q (2*Q))

set_option maxHeartbeats 1600000 in
def Good (N M U Q D L : ℕ) (a : ℤ) (ξ : ℝ) (β γ : ℕ → ℝ) (e : ℝ) :=
  ∀ Y V J₁ J₂ : Finset Point, (∀ B ∈ Y, B ⊆ large N a.natAbs ξ) →
  (∀ G ∈ V, G ⊆ small N a.natAbs ξ) → Box N a ξ D J₁ → Box N a ξ L J₂ →
  ∀ u v : Point → ℝ, (∀ A ∈ J₁, |u A| ≤ 1) → (∀ A ∈ J₂, |v A| ≤ 1) →
    ∑ p ∈ gate Q Y V, (#(first p).divisors:ℝ)^2 *
      ‖duo J₁ J₂ u v (Moving.sumError M U a β γ) (first p)‖ ≤ e

set_option maxHeartbeats 1600000 in
theorem medium (hg : Center.PrimitiveGRH) (p₀ i : ℕ) :
    ∀ᶠ j : ℕ in atTop, let H := (2^j:ℕ)
      ∀ N ξ, Scale N H ξ → ∀ a : ℤ, a ≠ 0 → a.natAbs ≤ N →
      ∀ M U Q D L, Moving.Sizes r6η H M U Q D L → (∃ b : ℕ, D*L = 2^b) →
      ∀ c β γ, Moving.Cluster M β → Moving.Short H U W c i a γ →
      (∀ m n, β m ≠ 0 → γ n ≠ 0 → m*n < H) →
      Good N M U Q D L a ξ β γ ((H:ℝ)/Real.log H^p₀) := by
  have t := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ)<2)
  have d := t.eventually (((tendsto_rpow_atTop (by norm_num [r6η] : 0 < r6η)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (W:ℝ))
  filter_upwards [Moving.clustered hg (by norm_num [r6η] : 0 < r6η)
      (by norm_num [r6η]) p₀ i,d] with
    j e w H N ξ z a y r M U Q D L g b c β γ hm hu v Y V J₁ J₂ hy hv t₁ t₂ u₁ v₁ h₁ h₂
  let S := (gate Q Y V).image first
  have h (k) (hk : k ∈ S) : k ∈ Ico Q (2*Q) ∧ W.Coprime k ∧ a.natAbs.Coprime k := by
    obtain ⟨⟨B,G⟩,l,rfl⟩ := mem_image.mp hk
    obtain ⟨p,s⟩ := mem_filter.mp l
    obtain ⟨m,n⟩ := mem_product.mp p
    exact ⟨s,first_units z.big (hy B m) (hv G n)⟩
  have t := t₂.block z h₂
  have f := e a y ((Nat.cast_le.mpr r).trans z.shift) _ _ _ _ _ g b W c w S
    (fun _ e => (h _ e).1) (fun _ e => (h _ e).2.1) (fun _ e => (h _ e).2.2)
    _ _ _ _ (t₁.block z h₁).1 t.1 t.2 hm hu v
  unfold S at f
  have ins : Set.InjOn first ↑(gate Q Y V) := (first_inj z.big hy hv).mono (filter_subset _ _)
  rw [sum_image ins] at f
  simp_rw [duo_eq z.big t₁ t₂] at f
  exact f

end
end R124.Paper.Narrow.Placement
end

-- R124Port.TensorDual
section
namespace R124.Paper.Tensor
open Finset Filter Sift.Cube
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1500000 in
abbrev Weight := Point → ℂ
set_option maxHeartbeats 1500000 in
abbrev Kernel := Point → Point → Point → ℂ
variable {V X Y Z : Finset Point} {u v w : Weight} {F G : Kernel} {e a b : ℝ}

set_option maxHeartbeats 1500000 in
def Ball (X : Finset Point) (u : Weight) := ∀ A ∈ X, ‖u A‖ ≤ 1
set_option maxHeartbeats 1500000 in
def RealBall (X : Finset Point) (u : Point → ℝ) := ∀ A ∈ X, |u A| ≤ 1
set_option maxHeartbeats 1500000 in
def liftR (u : Point → ℝ) : Weight := fun A => (u A:ℂ)

set_option maxHeartbeats 1500000 in
theorem Ball.re (x : Ball X u) : RealBall X (fun i => (u i).re) :=
  fun _ b => (Complex.abs_re_le_norm _).trans (x _ b)
set_option maxHeartbeats 1500000 in
theorem Ball.im (x : Ball X u) : RealBall X (fun i => (u i).im) :=
  fun _ b => (Complex.abs_im_le_norm _).trans (x _ b)
set_option maxHeartbeats 1500000 in
theorem Ball.mul (x : Ball X u) (y : Ball X v) : Ball X (fun i => u i * v i) :=
  fun i b => (norm_mul_le _ _).trans ((mul_le_mul (x _ b) (y _ b)
    (norm_nonneg _) zero_le_one).trans (by norm_num))

set_option maxHeartbeats 1500000 in
def test (X Y Z : Finset Point) (u v w : Weight) (F : Kernel) :=
  ∑ A ∈ X, ∑ B ∈ Y, ∑ C ∈ Z, u A * v B * w C * F A B C
set_option maxHeartbeats 1500000 in
def Holds (X Y Z : Finset Point) (F : Kernel) (e : ℝ) :=
  ∀ u v w, Ball X u → Ball Y v → Ball Z w → ‖test X Y Z u v w F‖ ≤ e
set_option maxHeartbeats 1500000 in
def Scalar (X Y Z : Finset Point) (F : Kernel) (e : ℝ) :=
  ∀ u v w, RealBall X u → RealBall Y v → RealBall Z w →
    ‖test X Y Z (liftR u) (liftR v) (liftR w) F‖ ≤ e

set_option maxHeartbeats 1500000 in
theorem double {P : Weight → ℂ}
    (s : ∀ f : Weight, P f = P (liftR (fun i => (f i).re)) +
        Complex.I * P (liftR (fun i => (f i).im)))
    (h : ∀ x, RealBall X x → ‖P (liftR x)‖ ≤ e) (u : Weight) (v : Ball X u) :
    ‖P u‖ ≤ 2*e := by
  rw [s u]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,two_mul]
  exact add_le_add (h _ v.re) (h _ v.im)

set_option maxHeartbeats 1500000 in
theorem Scalar.extend (h : Scalar X Y Z F e) : Holds X Y Z F (8*e) := by
  intro x y z xb yb zb
  rw [show 8*e=2*(2*(2*e)) by ring]
  apply double (P:=fun w => test X Y Z x y w F) _ _ z zb
  swap
  · intro w wf
    apply double (P:=fun v => test X Y Z x v (liftR w) F) _ _ y yb
    swap
    · intro v vf
      apply double (P:=fun u => test X Y Z u (liftR v) (liftR w) F) _ _ x xb
      swap
      · exact fun u uf => h u v w uf vf wf
      · intro f
        simp only [test,liftR,mul_sum,←sum_add_distrib]
        refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => sum_congr rfl fun C _ => ?_
        conv_lhs => rw [←Complex.re_add_im (f A)]
        ring
    · intro f
      simp only [test,liftR,mul_sum,←sum_add_distrib]
      refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => sum_congr rfl fun C _ => ?_
      conv_lhs => rw [←Complex.re_add_im (f B)]
      ring
  · intro f
    simp only [test,liftR,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => sum_congr rfl fun C _ => ?_
    conv_lhs => rw [←Complex.re_add_im (f C)]
    ring

end
end R124.Paper.Tensor
end

-- R124Port.PlacingTensor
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
variable {G P : Point} {a : ℤ} {I J S : Finset ℕ} {x : ℕ → ℝ}
variable {Y Z V J₁ J₂ J₃ : Finset Point} {u v : Point → ℝ} {β γ : ℕ → ℝ} {p₀ i : ℕ}
variable {e : ℝ} {E : ℕ → ℂ} {δ : Point → ℝ}
open Tensor

set_option maxHeartbeats 1600000 in
def term (Q : ℕ) (V : Finset Point) (δ : Point → ℝ) (E : ℕ → ℂ) : Kernel :=
  fun B C K => ∑ G ∈ V, if first (B,G) ∈ Ico Q (2*Q) then
    (δ G:ℂ)*E (first (B,G)*(Euler.pack C*Euler.pack K)) else 0

set_option maxHeartbeats 1600000 in
theorem transpose (Q : ℕ) (u v w : Point → ℝ) (Y V J₁ J₂ : Finset Point)
    (δ : Point → ℝ) (E : ℕ → ℂ) :
    test Y J₁ J₂ (liftR u) (liftR v) (liftR w) (term Q V δ E) =
      ∑ p ∈ gate Q Y V, (u p.1:ℂ)*δ p.2 * duo J₁ J₂ v w E (first p) := by
  rw [Tensor.test,gate,sum_filter,sum_product]
  refine sum_congr rfl (fun B _ => ?_)
  unfold term
  simp only [mul_sum]
  rw [sum_comm (s:=J₁) (t:=J₂)]
  simp_rw [sum_comm (s:=J₁) (t:=V)]
  rw [sum_comm (s:=J₂) (t:=V)]
  refine sum_congr rfl fun G _ => ?_
  split
  · next g =>
    simp only [ite_eq_left g,duo,mul_sum,liftR]
    rw [sum_comm (s:=J₂)]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  next g => simp [g]

set_option maxHeartbeats 1600000 in
def Bounded (N : ℕ) (d : ℕ) (ξ : ℝ) (V : Finset Point) (δ : Point → ℝ) :=
  ∀ G ∈ V, G ⊆ small N d ξ ∧ |δ G| ≤ 8 * (#(Euler.pack G).divisors:ℝ)^2

set_option maxHeartbeats 1600000 in
theorem Good.tensor (z : 1 < N) (h : Good N M U Q D L a ξ β γ e)
    (y : ∀ B ∈ Y, B ⊆ large N a.natAbs ξ) (v : Bounded N a.natAbs ξ V δ)
    (d : Box N a ξ D J₁) (l : Box N a ξ L J₂) :
    Holds Y J₁ J₂ (term Q V δ (Moving.sumError M U a β γ)) (64*e) := by
  rw [show 64*e=8*(8*e) by ring]
  apply Scalar.extend
  intro f u w m h₁ h₂
  rw [transpose]
  have b := h Y V J₁ J₂ y (fun G g => (v _ g).1) d l u w h₁ h₂
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left b
    (by norm_num : (0:ℝ) ≤ 8)))
  rw [mul_sum]
  refine sum_le_sum (fun p ip => ?_)
  obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp ip).1
  have t := (large_prime z (y _ i)).1.pos
  obtain ⟨q,r⟩ := v _ j
  have k := Nat.mul_pos t (small_prime z q).1.pos
  have a' : |δ p.2| ≤ 8*(#(first p).divisors:ℝ)^2 := r.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr (card_le_card
        (Nat.divisors_subset_of_dvd k.ne' (dvd_mul_left _ _)))) _) (by norm_num))
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,←mul_assoc (8:ℝ)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) (m _ i)).trans a') (norm_nonneg _)

end
end R124.Paper.Narrow.Placement
end

-- R124Port.TensorPartition
section
namespace R124.Paper.Tensor
open Finset Filter Sift.Cube
open scoped Topology Classical
noncomputable section
variable {V X Y Z : Finset Point} {u v w : Weight} {F G : Kernel} {e a b : ℝ}

set_option maxHeartbeats 1500000 in
def bin (N : ℕ) (X : Finset Point) (l : ℕ) :=
  X.filter (fun A => Nat.log N (Euler.pack A) = l)

set_option maxHeartbeats 1500000 in
theorem box (l : ℕ) (X : Finset Point) {A : Point} (p : 0 < Euler.pack A) (a : A ∈ X) :
    A ∈ bin 2 X l ↔ Euler.pack A ∈ Ico (2^l) (2*2^l) := by
  rw [bin,mem_filter,and_iff_right a,mem_Ico,mul_comm,←pow_succ]
  refine ⟨fun e => ?_,fun t => Nat.log_eq_of_pow_le_of_lt_pow t.1 t.2⟩
  rw [←e]
  exact ⟨Nat.pow_log_le_self _ p.ne',Nat.lt_pow_succ_log_self (by decide) _⟩

set_option maxHeartbeats 1500000 in
def Below (m : ℕ) (X : Finset Point) :=
  ∀ A ∈ X, 0 < Euler.pack A ∧ Euler.pack A ≤ 2^m

set_option maxHeartbeats 1500000 in
theorem bin_sum {m : ℕ} (n : Below m X) (f : Point → ℂ) :
    ∑ A ∈ X, f A = ∑ l ∈ range (m+1), ∑ A ∈ bin 2 X l, f A := by
  symm
  apply sum_fiberwise_of_maps_to (g:=fun A => Nat.log 2 (Euler.pack A))
  intro A b
  rw [mem_range,Nat.lt_succ_iff,←Nat.log_pow (by decide : 1 < 2) m]
  exact Nat.log_mono_right (n _ b).2

set_option maxHeartbeats 1500000 in
theorem Holds.weaken (t : Holds X Y Z F e) (q : e ≤ a) : Holds X Y Z F a :=
  fun _ _ _ u v w => (t _ _ _ u v w).trans q

set_option maxHeartbeats 1500000 in
theorem Holds.empty (q : 0 ≤ e)
    (x : ∀ A ∈ X, ∀ B ∈ Y, ∀ C ∈ Z, F A B C = 0) : Holds X Y Z F e := by
  intro u v w _ _ _
  have h : test X Y Z u v w F = 0 :=
    sum_eq_zero (fun i a => sum_eq_zero (fun j b => sum_eq_zero (fun k c => by rw [x _ a _ b _ c,mul_zero])))
  rwa [h,norm_zero]

set_option maxHeartbeats 1500000 in
theorem combine {ι : Type*} (s : Finset ι) {c : ι → Kernel}
    (d : ∀ i ∈ s, Holds X Y Z (c i) e)
    (t : ∀ A ∈ X, ∀ B ∈ Y, ∀ C ∈ Z, F A B C = ∑ i ∈ s, c i A B C) :
    Holds X Y Z F (#s*e) := by
  intro u v w hu hv hw
  have f : test X Y Z u v w F = ∑ i ∈ s, test X Y Z u v w (c i) := by
    unfold test
    rw [sum_comm (s:=s)]
    refine sum_congr rfl (fun A m => ?_)
    rw [sum_comm (s:=s)]
    refine sum_congr rfl (fun B n => ?_)
    rw [sum_comm (s:=s)]
    refine sum_congr rfl (fun C j => ?_)
    rw [t _ m _ n _ j,mul_sum]
  rw [f]
  exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun i h => d i h u v w hu hv hw)).trans_eq
    (by rw [nsmul_eq_mul]))

set_option maxHeartbeats 1500000 in
theorem gather {m : ℕ} (a : Below m Y) (b : Below m Z)
    (t : ∀ d ∈ range (m+1), ∀ l ∈ range (m+1), Holds X (bin 2 Y d) (bin 2 Z l) F e) :
    Holds X Y Z F (((m:ℝ)+1)^2*e) := by
  intro u v w hu hv hw
  have f : test X Y Z u v w F =
      ∑ d ∈ range (m+1), ∑ l ∈ range (m+1), test X (bin 2 Y d) (bin 2 Z l) u v w F := by
    unfold test
    simp_rw [sum_comm (s:=range (m+1)) (t:=X)]
    refine sum_congr rfl fun A _ => ?_
    rw [bin_sum a]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm (s:=range (m+1))]
    exact sum_congr rfl fun _ _ => bin_sum b _
  rw [f]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ _ ∈ range (m+1), ∑ _ ∈ range (m+1), e) ?_
    (by simp [sq,mul_assoc])
  exact sum_le_sum fun d hd => (norm_sum_le _ _).trans (sum_le_sum fun l hl => t d hd l hl _ _ _
    hu (fun _ x => hv _ (mem_filter.mp x).1) (fun _ x => hw _ (mem_filter.mp x).1))

end
end R124.Paper.Tensor
end

-- R124Port.PlacingFrame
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
variable {G P : Point} {a : ℤ} {I J S : Finset ℕ} {x : ℕ → ℝ}
variable {Y Z V J₁ J₂ J₃ : Finset Point} {u v : Point → ℝ} {β γ : ℕ → ℝ} {p₀ i : ℕ}
variable {e : ℝ} {E : ℕ → ℂ} {δ : Point → ℝ}
open Tensor
variable {j : ℕ} {s₁ s₂ s₃ : ℝ}

set_option maxHeartbeats 1600000 in
structure Cover (N : ℕ) (d : ℕ) (ξ : ℝ) (V : Finset Point) (δ : Point → ℝ) : Prop where
  fees : Bounded N d ξ V δ
  low : ∀ G ∈ V, (Euler.pack G:ℝ) ≤ (N:ℝ)^(0.0000004:ℝ)

set_option maxHeartbeats 1600000 in
theorem polynomial {w : Point → ℝ} {u : Row N} (r : Ready α ξ)
    (s : α ≤ 1/10^7) (h : ∀ B ∈ support (table u ξ) (Density.scale N α), |w B| ≤ 1)
    (k : Bool) :
    Cover N u.d ξ (Lcm.pool (table u ξ) (Density.scale N α))
      (Lcm.row (table u ξ) (Density.scale N α) w k (tail (ξ/α))) := by
  have d := tiny u r
  constructor
  · intro G g
    have t := (Lcm.marker d g).1
    exact ⟨t,Lcm.cost r.tiny h k (d.primes.sub t)⟩
  intro G g
  have p : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from (show 1 < N from u.big).le)
  refine (Lcm.marker d g).2.trans ?_
  rw [←Real.rpow_mul_natCast (show 0 ≤ (N:ℝ) by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le p
  norm_num [Plan.scale]
  linarith

set_option maxHeartbeats 1600000 in
structure Band (N H : ℕ) (d : ℕ) (ξ s : ℝ) (Y : Finset Point) : Prop where
  sub : ∀ B ∈ Y, B ⊆ large N d ξ
  thin : ∀ B ∈ Y, |r6Log H (Euler.pack B) - ratio N H*s| ≤ 0.0000005
  short : ∀ B ∈ Y, (Euler.pack B:ℝ) ≤ (H:ℝ)^(0.7:ℝ)

set_option maxHeartbeats 1600000 in
theorem Band.cap (b : Band N H a.natAbs ξ s₁ Y) (c : Scale N H ξ) (m : H = 2^j) :
    Below j Y := by
  intro B r
  have i : 1 ≤ (H:ℝ) := by exact_mod_cast c.large.le
  refine ⟨(large_prime c.big (b.sub _ r)).1.pos,?_⟩
  have l := (b.short B r).trans (Real.rpow_le_rpow_of_exponent_le i
    (by norm_num : (0.7:ℝ) ≤ 1))
  rw [Real.rpow_one] at l
  exact (Nat.cast_le.mp l).trans m.le

set_option maxHeartbeats 1600000 in
theorem Band.tag (b : Band N H a.natAbs ξ s₁ Y) (c : Scale N H ξ) (j : ℕ) :
    Box N a ξ (2^j) (bin 2 Y j) := by
  refine ⟨fun B r => b.sub B (mem_filter.mp r).1,?_⟩
  intro B r
  have i := (mem_filter.mp r).1
  exact (Tensor.box j Y (large_prime c.big (b.sub _ i)).1.pos i).mp r

set_option maxHeartbeats 1600000 in
theorem Band.front (b : Band N H a.natAbs ξ s₁ Y) (c : Scale N H ξ)
    (d : Cover N a.natAbs ξ V δ) (B : Point) (u : B ∈ Y) (G : Point) (v : G ∈ V) :
    0 < first (B,G) ∧ first (B,G) ≤ H := by
  have j := Nat.mul_pos (large_prime c.big (b.sub B u)).1.pos
    (small_prime c.big (d.fees G v).1).1.pos
  have p : (0:ℝ) < H := by exact_mod_cast Nat.zero_lt_of_lt c.large
  have n : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt c.big
  have l := mul_le_mul (b.short B u) (d.low _ v) (by positivity) (by positivity)
  refine ⟨j,(Nat.cast_le (α:=ℝ)).mp ?_⟩
  rw [first,Nat.cast_mul]
  refine l.trans ?_
  rw [Real.rpow_def_of_pos p,Real.rpow_def_of_pos n,←Real.exp_add,←Real.log_le_log_iff
    (Real.exp_pos _) p,Real.log_exp]
  linarith only [c.hi,c.pos]

end
end R124.Paper.Narrow.Placement
end

-- R124Port.PlacingCheck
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
variable {G P : Point} {a : ℤ} {I J S : Finset ℕ} {x : ℕ → ℝ}
variable {Y Z V J₁ J₂ J₃ : Finset Point} {u v : Point → ℝ} {β γ : ℕ → ℝ} {p₀ i : ℕ}
variable {e : ℝ} {E : ℕ → ℂ} {δ : Point → ℝ}
open Tensor
variable {j : ℕ} {s₁ s₂ s₃ : ℝ}

set_option maxHeartbeats 1600000 in
structure Scene (N H M U : ℕ) (a : ℤ) (ξ : ℝ) (Y J₁ J₂ : Finset Point)
    (s₁ s₂ s₃ : ℝ) : Prop where
  shade : Scale N H ξ
  ambient : Plan.Ambient (ratio N H) (r6Log H U)
  bottom : H ≤ 10000000*M*U
  top : M*U ≤ H
  pos : 0 < U
  b : Band N H a.natAbs ξ s₁ Y
  c : Band N H a.natAbs ξ s₂ J₁
  k : Band N H a.natAbs ξ s₃ J₂
  safe : ∀ q d l, Plan.Near (ratio N H) s₁ q → Plan.Near (ratio N H) s₂ d →
    Plan.Near (ratio N H) s₃ l → Plan.Budget (r6Log H U) q d l

set_option maxHeartbeats 1600000 in
theorem Scene.accept (h : Scene N H M U a ξ Y J₁ J₂ s₁ s₂ s₃) (g : Cover N a.natAbs ξ V δ)
    (v : (B,G) ∈ gate Q Y V)
    (m : C ∈ J₁) (w : Euler.pack C ∈ Ico D (2*D))
    (n : K ∈ J₂) (t : Euler.pack K ∈ Ico L (2*L)) :
    Moving.Sizes r6η H M U Q D L := by
  obtain ⟨v₀,y⟩ := mem_filter.mp v
  obtain ⟨i,j⟩ := mem_product.mp v₀
  have z := h.shade
  have f := z.bucket (large_prime z.big (h.b.sub _ i)).1.pos
    (small_prime z.big (g.fees _ j).1).1.pos (g.low _ j) y (h.b.thin _ i)
  have r := z.bin (large_prime z.big (h.c.sub _ m)).1.pos w (h.c.thin _ m)
  have b := z.bin (large_prime z.big (h.k.sub _ n)).1.pos t (h.k.thin _ n)
  have a₁ := (mem_Ico.mp y).2
  have a₂ := (mem_Ico.mp w).2
  have a₃ := (mem_Ico.mp t).2
  exact Plan.Budget.sizes h.ambient (h.safe _ _ _ f r b) h.pos (by omega) (by omega)
    (by omega) h.bottom h.top

set_option maxHeartbeats 1600000 in
def Costs (H M U : ℕ) (a : ℤ) (ξ : ℝ) (N : ℕ) (β γ : ℕ → ℝ) (e : ℝ) :=
  ∀ Q D L, Moving.Sizes r6η H M U Q D L → (∃ b : ℕ, D*L = 2^b) →
    Good N M U Q D L a ξ β γ e

set_option maxHeartbeats 1600000 in
theorem Scene.restrict_three (h : Scene N H M U a ξ Y J₁ J₂ s₁ s₂ s₃)
    (g : Cover N a.natAbs ξ V δ) (d l Q : ℕ)
    (z : Costs H M U a ξ N β γ e) (p : 0 ≤ e) :
    Holds Y (bin 2 J₁ d) (bin 2 J₂ l) (term Q V δ (Moving.sumError M U a β γ)) (64*e) := by
  have t₁ := h.c.tag (a:=a) h.shade d
  have t₂ := h.k.tag (a:=a) h.shade l
  by_cases y : Moving.Sizes r6η H M U Q (2^d) (2^l)
  · exact (z _ _ _ y ⟨d+l,(pow_add _ _ _).symm⟩).tensor h.shade.big h.b.sub g.fees t₁ t₂
  apply Holds.empty (by positivity)
  intro B b C c K k
  refine sum_eq_zero fun G x => ite_eq_right (fun v => y ?_)
  exact h.accept g (mem_filter.mpr ⟨mem_product.mpr ⟨b,x⟩,v⟩)
    (mem_filter.mp c).1 (t₁.bound _ c) (mem_filter.mp k).1 (t₂.bound _ k)

set_option maxHeartbeats 1600000 in
def fee (V : Finset Point) (δ : Point → ℝ) (E : ℕ → ℂ) (m : ℕ) :=
  ∑ G ∈ V, (δ G:ℂ)*E (m*Euler.pack G)

set_option maxHeartbeats 1600000 in
def raw (E : ℕ → ℂ) : Kernel :=
  fun B C K => E (Euler.pack B * (Euler.pack C * Euler.pack K))

set_option maxHeartbeats 1600000 in
theorem Scene.partition (h : Scene N H M U a ξ Y J₁ J₂ s₁ s₂ s₃)
    (g : Cover N a.natAbs ξ V δ) (m : H = 2^j) (b : B ∈ Y) (C K : Point) (E : ℕ → ℂ) :
    raw (fee V δ E) B C K = ∑ i ∈ range (j+1), term (2^i) V δ E B C K := by
  unfold raw fee term
  rw [sum_comm (s:=range (j+1))]
  refine sum_congr rfl (fun G v => ?_)
  have t := h.b.front (a:=a) h.shade g B b G v
  let p := first (B,G)
  have r : p ≤ 2^j := t.2.trans m.le
  have y : Nat.log 2 p ∈ range (j+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((Nat.log_mono_right r).trans_eq (Nat.log_pow (by decide) _)))
  rw [sum_eq_single_of_mem _ y]
  · rw [ite_eq_left (by
      rw [mem_Ico,mul_comm (2:ℕ),←pow_succ]
      exact ⟨Nat.pow_log_le_self _ t.1.ne',Nat.lt_pow_succ_log_self (by decide) _⟩),first]
    congr 2
    ring
  intro i _ n
  refine ite_eq_right fun q => n (Eq.symm ?_)
  rw [mem_Ico,mul_comm (2:ℕ),←pow_succ] at q
  exact Nat.log_eq_of_pow_le_of_lt_pow q.1 q.2

set_option maxHeartbeats 1600000 in
theorem Scene.estimate (h : Scene N H M U a ξ Y J₁ J₂ s₁ s₂ s₃)
    (g : Cover N a.natAbs ξ V δ) (m : H = 2^j) (z : Costs H M U a ξ N β γ e) (p : 0 ≤ e) :
    Holds Y J₁ J₂ (raw (fee V δ (Moving.sumError M U a β γ))) (64*((j:ℝ)+1)^3*e) := by
  have u : 64*((j:ℝ)+1)^3*e =
      (#(range (j+1)):ℝ)*(((j:ℝ)+1)^2*(64*e)) := by simp only [card_range,Nat.cast_add,Nat.cast_one];ring
  rw [u]
  apply Tensor.combine (c:=fun i => term (2^i) V δ (Moving.sumError M U a β γ)) _
  · exact fun i _ => Tensor.gather (h.c.cap (a:=a) h.shade m) (h.k.cap (a:=a) h.shade m)
      (fun d _ l _ => h.restrict_three g d l _ z p)
  exact fun _ b _ _ _ _ => h.partition g m b _ _ _

end
end R124.Paper.Narrow.Placement
end

-- R124Port.AdjustedMix
section
namespace R124.Paper.Adjusted
open Finset Filter Curve Curve.Grid Sift Tree.Companion
open Marked PrimeTransfer Center Local Model
open scoped Topology Classical
noncomputable section

variable {u : Model.Input} {N : ℕ} {v : Knot → ℝ} {k : Knot}

set_option maxHeartbeats 1500000 in
theorem scaled_bound (h : u ∈ models) (hk : k ∈ u.nodes) (f : Narrow.Companion.Distribution h)
    {M ε : ℝ} (p : 1 ≤ M) (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Tree.Row N, ∀ rev : Bool,
      let s := onRow h a rev
      s.scalar ≤ M → Plan.scale*s.sift u k ≤ s.K*Tree.Companion.upper k + (s.K+1)*ε := by
  filter_upwards [Narrow.Companion.rough_bound h hk f p e] with N q
  intro a r s b
  have j : s.sift u k ≤ (s.scalar * (a.K/Plan.scale))*Tree.Companion.upper k +
      (s.scalar * (a.K/Plan.scale)+1)*ε := q (Narrow.original a) r b
  change Plan.scale*s.sift u k ≤ (s.scalar*a.K)*Tree.Companion.upper k + (s.scalar*a.K+1)*ε
  unfold Plan.scale at *
  linarith only [j,e]

set_option maxHeartbeats 1500000 in
theorem item_le (h : u ∈ models) (b : k ∈ u.nodes) (f : ClassLimits u v)
    (d : Narrow.Companion.Distribution h) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Tree.Row N, ∀ r : Bool,
      Plan.scale * item (onRow h a r) u k ≤
        a.K * slices u v u.nodes 0 * ((k.f:ℝ) / totalF u / 1.00934) + (a.K+1)*ε := by
  let S := slices u v u.nodes 0
  let i : ℝ := increment u k
  have sn : 0 ≤ S := (positive h f).1
  have un : 0 ≤ Tree.Companion.upper k := by unfold Tree.Companion.upper;positivity
  have ip : 0 < i := Rat.cast_pos.mpr (inc_pos (valid h) b)
  let δ := min 1 (ε/(i*(S+Tree.Companion.upper k+2)))
  have y : 0 < δ := by unfold δ;positivity
  have u₁ : δ ≤ 1 := min_le_left _ _
  have A := (le_div_iff₀ (by positivity : 0 < i*(S+Tree.Companion.upper k+2))).mp
    (show δ ≤ ε/(i*(S+Tree.Companion.upper k+2)) from min_le_right _ _)
  filter_upwards [scaled_bound h b d (show 1 ≤ S+1 by linarith) y,scaling h f y] with N q t
  intro a r
  let s := onRow h a r
  have w : s.scalar ≤ S + δ := t a r
  have U : s.K ≤ (S+δ)*a.K := mul_le_mul_of_nonneg_right w a.kn
  have P : s.K ≤ (S+1)*a.K := U.trans (by gcongr;exact a.kn)
  have R : (Plan.scale*s.sift u k) ≤ s.K*Tree.Companion.upper k + (s.K+1)*δ := q a r (by linarith)
  rw [item,←mass_share h b,mul_left_comm Plan.scale]
  change i*(Plan.scale*s.sift u k) ≤ a.K*S*(i*Tree.Companion.upper k)+(a.K+1)*ε
  have B : (Plan.scale*s.sift u k) ≤ a.K*S*Tree.Companion.upper k + (a.K+1)*(δ*(S+Tree.Companion.upper k+2)) := by
    linarith only [mul_le_mul_of_nonneg_right U un,mul_le_mul_of_nonneg_right P y.le,R,y,
      mul_nonneg y.le sn,mul_nonneg y.le un,mul_nonneg y.le a.kn]
  linarith only [mul_le_mul_of_nonneg_left B ip.le,
    mul_le_mul_of_nonneg_left A (add_nonneg a.kn zero_le_one)]

set_option maxHeartbeats 1500000 in
theorem list_mix (h : u ∈ models) (f : ClassLimits u v) (d : Narrow.Companion.Distribution h)
    (l : List Knot) (sub : ∀ k ∈ l, k ∈ u.nodes) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Tree.Row N, ∀ r : Bool,
      Plan.scale * (l.map (item (onRow h a r) u)).sum ≤
        a.K*slices u v u.nodes 0 * (((l.map Knot.f).sum:ℝ) / totalF u / 1.00934) + (a.K+1)*ε := by
  induction l generalizing ε with
  | nil =>
    refine Eventually.of_forall fun N a r => ?_
    simp only [List.map_nil,List.sum_nil,Nat.cast_zero,zero_div,mul_zero,zero_add]
    exact mul_nonneg (add_nonneg a.kn zero_le_one) e.le
  | cons x xs ih =>
    filter_upwards [item_le h (sub x (by simp)) f d (half_pos e),
      ih (fun k hk => sub k (List.mem_cons_of_mem _ hk)) (half_pos e)] with N q p
    intro a r
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add Plan.scale]
    exact (add_le_add (q a r) (p a r)).trans_eq (by ring)

set_option maxHeartbeats 1500000 in
theorem mixed_bound (h : u ∈ models) (f : ClassLimits u v) (d : Narrow.Companion.Distribution h)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Tree.Row N, ∀ r : Bool,
      Plan.scale * mixed (onRow h a r) u ≤
        a.K * (slices u v u.nodes 0 / 1.00934) + (a.K+1)*ε := by
  have y := valid h
  simp only [Model.valid,Bool.and_eq_true,decide_eq_true_eq] at y
  have z : 0 < totalF u := y.1.1.2.2.2.2.2.2
  filter_upwards [list_mix h f d u.nodes (fun _ q => q) e] with N r
  intro a b
  have q := r a b
  rw [show (u.nodes.map Knot.f).sum = totalF u from rfl,div_self (by positivity)] at q
  rw [mixed_eq]
  exact q.trans_eq (by ring)

end
end R124.Paper.Adjusted
end

-- R124Port.AdjustedOff
section
namespace R124.Paper.Adjusted
open Finset Filter Curve Curve.Grid Sift Tree.Companion
open Marked PrimeTransfer Center Local Model
open scoped Topology Classical
noncomputable section

variable {u : Model.Input} {N : ℕ} {v : Knot → ℝ} {k : Knot}

set_option maxHeartbeats 1500000 in
theorem class_bound (h : u ∈ models) (f : ClassLimits u v) (d : Narrow.Companion.Distribution h)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ ij ∈ off (cutoff N), (2:ℕ)^ij.2 ≤ 2^ij.1 →
      ∀ r : Bool, ∀ b ∈ range W, Plan.scale*per u N ij r b ≤
        (rate u v+ε)*Euler.classMain N ij b + ε := by
  have sn := (positive h f).1
  have g : 0 ≤ rate u v := div_nonneg sn (by norm_num)
  filter_upwards [unit_support h,mixed_bound h f d e,eventually_ge_atTop 2] with N z t n
  intro ij hi l r b hb
  by_cases y : b.Coprime W ∧ (b+Euler.shift ij).Coprime W
  · let a : Tree.Row N := ⟨ij,b,n,hi,l,hb,y.1,y.2⟩
    have k := (mul_le_mul_of_nonneg_left (per_le h a r) Plan.scale_pos.le).trans (t a r)
    change Plan.scale*per u N ij r b ≤ a.K*rate u v + (a.K+1)*ε at k
    exact k.trans_eq (by change _ = (rate u v+ε)*a.K + ε;ring)
  rw [vanish z l r hb y,mul_zero]
  exact add_nonneg (mul_nonneg (add_nonneg g e.le)
    (center_nn (Euler.positive_shift n hi l).1)) e.le

set_option maxHeartbeats 1500000 in
theorem pair_bound (h : u ∈ models) (f : ClassLimits u v) (d : Narrow.Companion.Distribution h)
    {δ : ℝ} (e : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ ij ∈ off (cutoff N),
      Plan.scale*pieceSum u N ij ≤ (rate u v + δ) * gapValue N W weight ij + W*(980000*δ) := by
  have c := add_pos_of_nonneg_of_pos (rate_nn h f) e
  have z := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.11)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (ge_mem_nhds (div_pos e c))
  filter_upwards [class_bound h f d e,Euler.gap_estimate,z] with N q b p
  have dir (ij) (hi : ij ∈ off (cutoff N)) (l : (2:ℕ)^ij.2 ≤ 2^ij.1) (r : Bool) :
      Plan.scale*pieceSum u N (orient r ij) ≤
        (rate u v+δ) * directedValue N W weight ij + W*(980000*δ) := by
    rw [by_class,directed_classes _ _ l]
    have s (x : ℕ) (hx : x ∈ range W) :
        Plan.scale*(weight (x+2^ij.1)^2*per u N ij r x) ≤
          (rate u v+δ)*(weight (x+2^ij.1)^2*centerClass N ij x) + 980000*δ := by
      have a := (le_div_iff₀ c).mp ((abs_le.mp (b ij hi l x)).2.trans p)
      have k : Plan.scale*per u N ij r x ≤ (rate u v+δ)*centerClass N ij x + 2*δ := by
        linarith only [q ij hi l r x hx,a]
      linarith only [mul_le_mul_of_nonneg_left k (sq_nonneg (weight (x+2^ij.1))),
        mul_le_mul_of_nonneg_right (weightSq (x+2^ij.1)) e.le]
    have w := sum_le_sum s
    rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_range] at w
    rw [← mul_sum] at w
    exact w
  intro ij hi
  unfold gapValue
  split
  · next l => exact dir ij hi l false
  next l =>
    obtain ⟨m,r⟩ := mem_filter.mp hi
    have w : ij.swap ∈ off (cutoff N) := mem_filter.mpr
      ⟨mem_product.mpr ⟨(mem_product.mp m).2,(mem_product.mp m).1⟩,Ne.symm r⟩
    exact dir ij.swap w (le_of_not_ge l) true

set_option maxHeartbeats 1500000 in
theorem off_bound (a : Upper mainOff 1.00934) (h : u ∈ models) (f : ClassLimits u v)
    (d : Narrow.Companion.Distribution h) :
    Upper (fun N => Plan.scale*major N (cutoff N) weight (Model.model u N) (mixture u N))
      (slices u v u.nodes 0) := by
  intro ε e
  let j := rate u v
  have y : 0 ≤ j := rate_nn h f
  let δ := min 1 (ε/(W*980000+j+4))
  have t : 0 < δ := by unfold δ;positivity
  have p := (le_div_iff₀ (by positivity : 0 < W*980000+j+4)).mp
    (show δ ≤ ε/(W*980000+j+4) from min_le_right _ _)
  have b : j*1.00934 = slices u v u.nodes 0 := div_mul_cancel₀ _ (by norm_num)
  have l : (j+δ)*(1.00934+δ) + W*(980000*δ) ≤ slices u v u.nodes 0 + ε := by
    have w : δ ≤ 1 := min_le_left _ _
    linarith only [t,b,p,mul_le_mul_of_nonneg_left w t.le]
  have lo : EvenLarge ≤ atTop := inf_le_left
  filter_upwards [(pair_bound h f d t).filter_mono lo,a δ t,
    (cutoff_tendsto.eventually_gt_atTop 0).filter_mono lo] with N r m n
  have q := sum_le_sum r
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul] at q
  have cs : ((off (cutoff N)).card:ℝ) ≤ (cutoff N:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (by simp)
  refine le_trans (b:=(j+δ)*mainOff N + W*(980000*δ)) ?_
    ((add_le_add (mul_le_mul_of_nonneg_left m (add_nonneg y t.le)) le_rfl).trans l)
  change Plan.scale*((∑ ij ∈ off (cutoff N), pieceSum u N ij) / (cutoff N:ℝ)^2) ≤ _
  rw [mainOff,←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity),add_mul,
    div_mul_cancel₀ _ (by positivity)]
  exact q.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right cs (by positivity)).trans_eq (mul_comm _ _)))

end
end R124.Paper.Adjusted
end

-- R124Port.AdjustedTable
section
namespace R124.Paper.Adjusted
open Filter Local Model Subtable Center
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def rise (h : ℕ) := (5000*h+4998)/4999

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem expand_height (h : ℕ) :
    (h:ℝ)/10^10 ≤ Plan.scale*height (rise h) := by
  have z : 5000*h ≤ 4999*rise h := by unfold rise;omega
  have q : (5000:ℝ)*h ≤ 4999*rise h := by exact_mod_cast z
  unfold Plan.scale height
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
structure Bound (r : Model.Input) (v : Knot → ℝ) : Prop where
  enclosures : Encloses r v
  difference : Upper (discrepancy weight (model r) (r.pos / (20000:ℝ))) 0
  diagonal : Upper (fun n => diag n (cutoff n) weight (model r n))
    ((diagCoeff:ℝ)*start v r.nodes)
  companion : Upper (fun n => Plan.scale * major n (cutoff n) weight (model r n) (mixture r n))
    (slices r v r.nodes 0)
  initial_nn : 0 ≤ start v r.nodes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem pushed_row {r : Model.Input} {v : Knot → ℝ} (ok : valid r = true)
    (h : Bound r v) {z : ℕ} (c : cost r ≤ (z:ℚ) / 10^10) :
    Upper (fun n => U weight n (r.pos / (20000:ℝ))) (height (rise z)) := by
  have t : (cost r:ℝ) ≤ (z:ℝ)/10^10 := by
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] using
      (Rat.cast_le.mpr c : (cost r:ℝ) ≤ (((z:ℚ)/10^10:ℚ):ℝ))
  have w := (cost_le h.enclosures).trans (t.trans (expand_height z))
  have b : Upper (fun n => major n (cutoff n) weight (model r n) (mixture r n))
      (slices r v r.nodes 0 / Plan.scale) := by
    intro ε he
    filter_upwards [h.companion _ (mul_pos he Plan.scale_pos)] with n a
    rw [←sub_le_iff_le_add,le_div_iff₀ Plan.scale_pos]
    linarith only [a]
  apply row_of_arithmetic (by unfold height;positivity) h.difference
    (Eventually.of_forall (support_model ok)) h.diagonal b
  rw [←le_sub_iff_add_le',div_le_iff₀ Plan.scale_pos]
  have d := mul_nonneg (by norm_num [diagCoeff] : (0:ℝ) ≤ diagCoeff) h.initial_nn
  linarith only [w,mul_le_of_le_one_left d Plan.scale_le_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def adjustedTable (keep : ℕ → Bool) : List Input → List Point → List Point
  | r::rs, (_,h)::bs =>
    if keep r.pos then (r.pos,rise h)::adjustedTable keep rs bs else adjustedTable keep rs bs
  | _,_ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def selected (keep : ℕ → Bool) := adjustedTable keep models (bands.drop 1)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def full (keep : ℕ → Bool) := (0,26652908348)::selected keep

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem exact_area : total (full small) = 9703583377133880 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem area : total (full small) ≤ 9703715000000000 := by rw [exact_area];decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem selected_bounds {a : ℕ} {rs : List Input} {bs : List Point}
    {keep : ℕ → Bool} (ok : rs.all valid = true)
    (data : checkBands a rs bs = true)
    (h : ∀ r ∈ rs, keep r.pos = true → ∃ v, Bound r v) :
    Bounds (U weight) (adjustedTable keep rs bs) := by
  induction rs generalizing a bs with
  | nil => simp [Bounds,adjustedTable]
  | cons r rs ih =>
    cases bs with
    | nil => simp [Bounds,adjustedTable]
    | cons b bs =>
      obtain ⟨x,y⟩ := b
      simp only [checkBands, Bool.and_eq_true,decide_eq_true_eq] at data
      simp only [List.all_cons,Bool.and_eq_true] at ok
      have t := ih ok.2 data.2 (fun k hk => h k (List.mem_cons_of_mem _ hk))
      rw [adjustedTable]
      split
      · rename_i hk
        obtain ⟨v,hv⟩ := h r (by simp) hk
        intro p hp
        rcases List.mem_cons.mp hp with hp|hp
        · subst p
          exact pushed_row ok.1 hv data.1.2
        · exact t p hp
      · exact t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
structure Reports (keep : ℕ → Bool) : Prop where
  localApprox : ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∃ _ : NeZero q, W ∣ q ∧
    Accuracy q ε
  initial : Initial weight
  comparisons : ∀ r ∈ models, keep r.pos = true → ∃ v, Bound r v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem guarded {keep : ℕ → Bool} (h : Reports keep) :
    Upper (fun N => |signed N (cutoff N) weight (Paper.residual N)|)
      (stepCost (total (full keep))) := by
  apply signed_bound
  intro p hp
  rcases List.mem_cons.mp hp with hp|hp
  · subst p
    simpa [height,xpos] using initial_row h.initial
  exact selected_bounds coefficients_ok.2 aligned h.comparisons p hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem guarded_lower {keep : ℕ → Bool} (h : Reports keep) (c : ℝ)
    (room : stepCost (total (full keep)) + c ≤ 0.990275) :
    ∀ᶠ N in EvenLarge, c ≤ signed N (cutoff N) weight mang := by
  have m := two_main_terms (w:=weight) (by
    intro ε he
    obtain ⟨q,hq,div,e⟩ := h.localApprox ε he
    exact ⟨q,hq,profile q,comparison_of_accuracy div e⟩)
  filter_upwards [m.1 0.000001 (by norm_num),m.2 0.000001 (by norm_num),
    guarded h 0.000001 (by norm_num)] with N h₂ h₃ ha
  have a := (abs_le.mp ha).1
  unfold M₂ at h₂
  unfold M₃ at h₃
  unfold signed at a ⊢
  linarith only [h₂,h₃,a,room]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem guarded_exists (h : Reports small) : Existence := by
  have s := guarded_lower h (1/10000) (by
    unfold stepCost
    have z : (total (full small):ℝ) ≤ 9703715000000000 := by exact_mod_cast area
    linarith)
  let v := fun n => weight n / 14
  have hv : ValidWeight v := by
    intro n
    unfold v
    constructor <;> linarith [actual_bounds n]
  have low : ∀ n, 0.001/14 ≤ v n :=
    fun n => div_le_div_of_nonneg_right (actual_bounds n).1 (by norm_num)
  have e := existence_signed hv (by norm_num : (0:ℝ)<0.001/14) low (by
    filter_upwards [s] with N hs
    unfold v
    rw [signed_scale]
    linarith)
  obtain ⟨n₀,prop⟩ := eventually_atTop.mp (eventually_inf_principal.mp e)
  refine ⟨n₀,fun N ge even => ?_⟩
  obtain ⟨r,p,q,ne,lo,ij,jk,up,eq⟩ := prop N ge even
  exact ⟨r.p,r.q,r.i,r.j,r.k,(prime_iff _).mp p,(prime_iff _).mp q,ne,lo,ij,jk,up,eq⟩

end
end R124.Paper.Adjusted
end

-- R124Port.AdjustedFinish
section
namespace R124.Paper.Adjusted
open Filter Local Model Center Tree.Companion
noncomputable section

set_option maxHeartbeats 1400000 in
structure Remaining : Prop where
  localFactors : FiniteLocal
  diagonal : momentD W weight ≤ 1.32
  differences : Upper mainOff 1.00934
  fixed : Narrow.Density.Input
  companion : ∀ u (h : u ∈ models), Subtable.small u.pos = true → Narrow.Companion.Distribution h
  histogram : ∀ u ∈ models, Subtable.small u.pos = true → Histogram u

set_option maxHeartbeats 1400000 in
theorem reports (hg : PrimitiveGRH) (h : Remaining) : Reports Subtable.small := by
  have g := all_of_primitive hg
  refine ⟨accuracy g h.localFactors,
    ⟨diagonal_of_moment g h.diagonal,off_limit g h.differences,
      off_sieve g (Narrow.Density.off hg h.fixed)⟩,?_⟩
  intro u r s
  obtain ⟨v,f,w⟩ := h.histogram u r s
  exact ⟨v,w,Transfer.circle_replacement hg r s,diagonal h.diagonal r f,
    off_bound h.differences r f (h.companion u r s),(positive r f).2⟩

set_option maxHeartbeats 1400000 in
theorem actual_lower (hg : PrimitiveGRH) (h : Remaining) :
    ∀ᶠ N in EvenLarge, 1/10000 ≤ signed N (cutoff N) weight mang :=
  guarded_lower (reports hg h) _ (by
    unfold Subtable.stepCost
    have z : (Subtable.total (full Subtable.small):ℝ) ≤ 9703715000000000 := by exact_mod_cast area
    linarith)

set_option maxHeartbeats 1400000 in
theorem finish (hg : PrimitiveGRH) (h : Remaining) : Existence :=
  guarded_exists (reports hg h)

end
end R124.Paper.Adjusted
end

-- R124Port.AdjustedHighCenter
section
namespace R124.Paper.Narrow.Companion
open Finset Filter Curve Curve.Grid Gauge Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Sift.Cube Model Moment Dispersion
variable {N q : ℕ} {u : Model.Input} {α : ℝ}

set_option maxHeartbeats 1000000 in
def Test.reduced (s : Test N) (q : ℕ) := ∑ i ∈ s.domain, if i.Coprime q then s.f i else 0
set_option maxHeartbeats 1000000 in
def Test.delta (s : Test N) (q : ℕ) := s.raw q - s.reduced q / q.totient

set_option maxHeartbeats 1000000 in
def onPrime (a : Row N) : Test N :=
  ⟨a,false,fun i => if i.Prime ∧ i ≤ endpoint N a.ij then Sift.unit N else 0,
    fun i => by split;exact unit_nn N;exact le_rfl⟩

set_option maxHeartbeats 1000000 in
def compDelta (s : Test N) (A Q : Point) := s.delta (Euler.pack A * Euler.pack Q)

set_option maxHeartbeats 1000000 in
def Aligned (s : Test N) (α : ℝ) (V : Point → Point → ℝ) :=
  ∀ A Q : Point, Euler.sound A → Euler.sound Q → (Euler.pack A).Coprime (Euler.pack Q) →
    Euler.pack A * Euler.pack Q ≤ N →
      |V A Q - compDelta s A Q| ≤ 2*(N:ℝ)^(-5*α)*mult A

set_option maxHeartbeats 1000000 in
theorem aligned_prime (hg : PrimitiveGRH) (a : 0 < α) (v : α < 1/1000) :
    ∀ᶠ N : ℕ in atTop, ∀ b : Row N, Aligned (onPrime b) α (Density.discrepancy b) := by
  filter_upwards [Tree.Companion.aligned_prime hg a v] with N t
  exact fun b => t (prev b)

set_option maxHeartbeats 1000000 in
theorem aligned_square (hg : PrimitiveGRH) (h : u ∈ models) (a : 0 < α) (v : α < 1/1000) :
    ∀ᶠ N : ℕ in atTop, ∀ b : Row N, ∀ r : Bool,
      Aligned (onRow h b r) α (onRow h b r).discrepancy := by
  filter_upwards [Tree.Companion.aligned_square hg h a v] with N t
  exact fun b r => t (prev b) r

end
end R124.Paper.Narrow.Companion
end

-- R124Port.AdjustedHighActual
section
namespace R124.Paper.Narrow.Companion
open Finset Filter Curve Curve.Grid Gauge Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Sift.Cube
variable {N : ℕ} {α ξ : ℝ}

set_option maxHeartbeats 1000000 in
theorem modulus_lt {T : Sample} {A Q : Point} (s : α < 1/1000)
    (p : A ⊆ T.P) (w : inWindow T.N α A) (d : (Euler.pack Q:ℝ) ≤ ((T.N:ℝ)^α)^3) :
    ((Euler.pack A * Euler.pack Q:ℕ):ℝ) ≤ (T.N:ℝ)^(299/500-ρ+3*α) ∧
    Euler.pack A * Euler.pack Q ≤ T.N := by
  have pn : 1 ≤ (T.N:ℝ) := by exact_mod_cast T.sample.big.le
  have x := zero_lt_one.trans_le pn
  have h := Real.rpow_le_rpow_of_exponent_le pn
    (le_trans (mul_le_mul_of_nonneg_left w.2.2 Plan.scale_pos.le)
      (mul_le_of_le_one_left (by norm_num [ρ] : (0:ℝ) ≤ 299/500-ρ) Plan.scale_le_one))
  rw [pow_exponent p] at h
  have k := mul_le_mul h d (Nat.cast_nonneg _) (by positivity)
  rw [←Real.rpow_mul_natCast x.le,←Real.rpow_add x,←Nat.cast_mul,Nat.cast_ofNat,mul_comm α] at k
  refine ⟨k,?_⟩
  have i := k.trans (Real.rpow_le_rpow_of_exponent_le pn
    (by linarith only [s,rp] : 299/500-ρ+3*α ≤ (1:ℝ)))
  rw [Real.rpow_one] at i
  exact_mod_cast i

set_option maxHeartbeats 1000000 in
def driven {N : ℕ} (a : Row N) (α ξ : ℝ) (u : Point → ℝ) (V : Point → Point → ℝ) : Signal :=
  fun k A => applyWeights (table a ξ) (scale N α) u (V A) (tail (ξ/α)) k

set_option maxHeartbeats 1000000 in
theorem linear {P : Point} {w : ℕ → ℝ} {u v v' : Point → ℝ} {r : ℝ} {k : Bool} :
    applyWeights P w u v r k - applyWeights P w u v' r k =
      applyWeights P w u (fun i => v i-v' i) r k := by
  have t (Q : Point) :
      Density.evaluate P w u (fun i => v i-v' i) Q =
      Density.evaluate P w u v Q - Density.evaluate P w u v' Q := by
    simp only [Density.evaluate,mul_sub,sum_sub_distrib]
  cases k <;>simp only [applyWeights,t,sum_sub_distrib,Bool.false_eq_true,ite_false,ite_true] <;> ring

set_option maxHeartbeats 1000000 in
theorem alignment {S : Test N} {V : Point → Point → ℝ} {u : Point → ℝ}
    (r : Ready α ξ) (s : α < 1/1000) (e : Aligned S α V)
    (m : Mesh N S.a.d ξ (ξ^3))
    (h : ∀ B ∈ support (table S.a ξ) (scale N α), |u B| ≤ 1) :
    CloseTo (S.a.actual m) (window N α (driven S.a α ξ u V))
      (window N α (driven S.a α ξ u (compDelta S))) (4*(N:ℝ)^(-(2*α))) := by
  intro k A b
  have c := (S.a.actual m).sound.sub b
  have g := mult_pos c
  have pn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from lt_trans Nat.one_pos m.big)
  rw [window,window]
  split
  · next w =>
    have y := tiny S.a r
    have l (Q : Point) (d : Q ⊆ table S.a ξ) (v : (Euler.pack Q:ℝ) ≤ ((N:ℝ)^α)^3) :=
      e A Q c (y.primes.sub d) (cop_sub (S.a.proper_mark m b).2 d) (modulus_lt s b w v).2
    rw [driven,driven,linear]
    have b₀ : 1 ≤ (N:ℝ) := by exact_mod_cast m.big.le
    have b₁ := Real.rpow_le_rpow_of_exponent_le b₀
      (mul_le_of_le_one_left r.reduced.le Plan.scale_le_one)
    have A₁ := fun Q d p => l Q d (le_trans p (pow_le_pow_left₀ (by positivity) b₁ 3))
    refine (weighted_size y r.tiny h (by positivity : 0 ≤ 2*(N:ℝ)^(-5*α)*mult A) A₁ k).trans ?_
    refine le_trans (b:=2*((N:ℝ)^α)^3 * (2*(N:ℝ)^(-5*α)*mult A)) (by gcongr) ?_
    rw [←Real.rpow_mul_natCast pn.le]
    push_cast
    rw [show -(2*α) = α*3+(-5)*α by ring,Real.rpow_add pn]
    exact le_of_eq (by ring)
  rw [sub_self,abs_zero]
  positivity

set_option maxHeartbeats 1000000 in
theorem twice (T : Sample) (α : ℝ) (f : Signal) :
    window T.N α (window T.N α f) = window T.N α f := by
  funext k A
  simp only [window];split <;> rfl

set_option maxHeartbeats 1000000 in
theorem masked {T : Sample} {f g : Signal} {ε : ℝ}
    (h : CloseTo T f g ε) (e : 0 ≤ ε) (α : ℝ) :
    CloseTo T (trim T.N α f) (trim T.N α g) ε := by
  intro k A b
  rw [trim,trim]
  split
  · rw [sub_self,abs_zero]
    exact mul_nonneg e (mult_pos (T.sound.sub b)).le
  exact h _ _ b

set_option maxHeartbeats 1000000 in
theorem compare_prime {T : Sample} {f g : Signal} {ε : ℝ}
    (x : T.ξ ≤ η) (s : α < 1/1000) (e : 0 ≤ ε)
    (h : CloseTo T (window T.N α f) (window T.N α g) ε) :
    |trace T (trim T.N α f) - primeBlocks T (window T.N α g)| ≤ ε*chargeP T.ξ := by
  have w := trace_error x e (masked h e α)
  rw [trace_short x s,trace_short x s,twice,twice] at w
  rwa [trace_short x s]

set_option maxHeartbeats 1000000 in
theorem compare_square {T : Sample} {f g : Signal} {ε y : ℝ}
    (x : T.ξ ≤ η) (s : α < 1/1000) (e : 0 ≤ ε)
    (h : CloseTo T (window T.N α f) (window T.N α g) ε) (u : y ≤ Adapt.mu) :
    |costs T α y (trim T.N α f) - squareBlocks T y (window T.N α g)| ≤ ε*chargeC T.ξ := by
  have w := costs_error x e (masked h e α) u α
  rw [costs_short x s _ u,costs_short x s _ u,twice,twice] at w
  rwa [costs_short x s _ u]

set_option maxHeartbeats 1000000 in
theorem raw_expression (s : Test N) (d : ℕ) :
    s.delta d = ∑ i ∈ s.domain, s.f i *
      ((if d ∣ s.mate i then (1:ℝ) else 0) -
        (if i.Coprime d then 1/(d.totient:ℝ) else 0)) := by
  rw [Test.delta,Test.raw,Test.reduced,sum_div,←sum_sub_distrib]
  refine sum_congr rfl (fun _ _ => ?_)
  split_ifs <;>ring

end
end R124.Paper.Narrow.Companion
end

-- R124Port.AdjustedHighResult
section
namespace R124.Paper.Narrow.Companion
open Finset Filter Curve Curve.Grid Gauge Sift
open Marked PrimeTransfer Center Local Density High
open scoped Topology Classical
noncomputable section

open Sift.Cube Model
variable {N : ℕ} {α ξ : ℝ} {u : Model.Input} {k : Knot}

set_option maxHeartbeats 1000000 in
def live (s : Test N) (α ξ : ℝ) (w : Point → ℝ) :=
  window N α (driven s.a α ξ w (compDelta s))

set_option maxHeartbeats 1000000 in
def primesOnly (α ξ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : Row N, ∀ m : Mesh N a.d ξ (ξ^3),
    ∀ w : Point → ℝ, (∀ B ∈ support (table a ξ) (scale N α), |w B| ≤ 1) →
      |primeBlocks (a.actual m) (live (onPrime a) α ξ w)| ≤ ε

set_option maxHeartbeats 1000000 in
def squaresOnly (h : u ∈ models) (k : Knot) (α ξ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : Row N, ∀ rev : Bool, ∀ m : Mesh N a.d ξ (ξ^3),
    ∀ w : Point → ℝ, (∀ B ∈ support (table a ξ) (scale N α), |w B| ≤ 1) →
      |squareBlocks ((onRow h a rev).actual m) (cap u k)
        (live (onRow h a rev) α ξ w)| ≤ ε

set_option maxHeartbeats 1000000 in
theorem high_of_primes (hg : PrimitiveGRH) (r : Ready α ξ) (x : ξ ≤ η)
    (s : α < 1/1000) (h : primesOnly α ξ) : highPrime α ξ := by
  intro ε e
  filter_upwards [aligned_prime hg r.reduced s,h _ (half_pos e),
    shrinking r.reduced e (chargeP ξ)] with N d p o
  intro a m w v
  have l := alignment r s (d a) m v
  have t := compare_prime (T:=a.actual m) x s (by positivity : 0 ≤ 4*(N:ℝ)^(-(2*α))) l
  exact squeeze t o (p a m w v)

set_option maxHeartbeats 1000000 in
theorem high_of_squares (hg : PrimitiveGRH) (h : u ∈ models) (b : k ∈ u.nodes)
    (r : Ready α ξ) (x : ξ ≤ η) (s : α < 1/1000) (t : squaresOnly h k α ξ) :
    highSquare h k α ξ := by
  intro ε e
  filter_upwards [aligned_square hg h r.reduced s,t _ (half_pos e),
    shrinking r.reduced e (chargeC ξ)] with N d p o
  intro a rev m w v
  let S := onRow h a rev
  have l : CloseTo (S.actual m)
      (window N α (S.signal α ξ w)) (live S α ξ w) (4*(N:ℝ)^(-(2*α))) :=
    alignment r s (d a rev) m v
  have z := compare_square (T:=S.actual m) (g:=driven S.a α ξ w (compDelta S))
    x s (by positivity : 0 ≤ 4*(N:ℝ)^(-(2*α))) l (cap_ok h b).2.2
  exact squeeze z o (p a rev m w v)

set_option maxHeartbeats 1000000 in
def LargeSquares (h : u ∈ models) := ∀ k ∈ u.nodes, Available (squaresOnly h k)

set_option maxHeartbeats 1000000 in
structure Outstanding : Prop where
  localFactors : Center.FiniteLocal
  diagonal : momentD W weight ≤ 1.32
  differences : Upper mainOff 1.00934
  primes : Available primesOnly
  weights : ∀ u (h : u ∈ models), Subtable.small u.pos = true → LargeSquares h
  numbers : ∀ u ∈ models, Subtable.small u.pos = true → Rough.RangeTest u

set_option maxHeartbeats 1000000 in
theorem bridge (hg : PrimitiveGRH) (h : Outstanding) : Adjusted.Remaining := by
  refine ⟨h.localFactors,h.diagonal,h.differences,?_,?_,?_⟩
  · exact shrink h.primes (fun _ _ r x s z => prime_full hg r x s (high_of_primes hg r x s z))
  · intro u a v
    exact square_all hg a (fun k b => shrink (h.weights u a v k b) (fun _ _ => high_of_squares hg a b))
  intro u a v
  exact Tree.Companion.hist_all hg a ((Rough.numerical a).mpr (h.numbers u a v))

set_option maxHeartbeats 1000000 in
theorem large_suffices (hg : PrimitiveGRH) (h : Outstanding) : Existence :=
  Adjusted.finish hg (bridge hg h)

end
end R124.Paper.Narrow.Companion
end

-- R124Port.PlacingActual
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
variable {G P : Point} {a : ℤ} {I J S : Finset ℕ} {x : ℕ → ℝ}
variable {Y Z V J₁ J₂ J₃ : Finset Point} {u v : Point → ℝ} {β γ : ℕ → ℝ} {p₀ i : ℕ}
variable {e : ℝ} {E : ℕ → ℂ} {δ : Point → ℝ}
open Tensor
variable {j : ℕ} {s₁ s₂ s₃ : ℝ}

set_option maxHeartbeats 1600000 in
theorem scale_event (r : 0 < ξ) :
    ∀ᶠ H : ℕ in atTop, ∀ N, Close N H → Scale N H ξ := by
  have x := tendsto_natCast_atTop_atTop (R:=ℝ)
  have v := mul_pos Plan.scale_pos r
  filter_upwards [Moving.cutoff_lt (half_pos v),Moving.cutoff_lower 1,
    (Real.tendsto_log_atTop.comp x).eventually_ge_atTop 2,eventually_ge_atTop 1]
    with H t l g b N q
  refine ⟨q,?_,?_⟩
  · have p : 0 < (H:ℝ) := by exact_mod_cast b
    have n : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt q.big
    refine t.le.trans ?_
    rw [Real.rpow_def_of_pos p,Real.rpow_def_of_pos n,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right q.lo v.le,mul_pos q.pos v]
  · have z := l H b le_rfl
    rw [pow_one] at z
    refine le_trans (b:=Dispersion.height (2*H)) ?_ z
    have s : 2 ≤ Real.log (↑(2*H:ℕ):ℝ) := le_trans (show 2 ≤ Real.log H from g)
      (Real.log_le_log (by positivity) (by exact_mod_cast (show H ≤ 2*H by omega)))
    have y := (Dispersion.height_bound s).2.2
    exact_mod_cast s.trans y

set_option maxHeartbeats 1600000 in
structure Region (N : ℕ) (a : ℤ) (ξ : ℝ) (Y : Finset Point) (s : ℝ) : Prop where
  sub : ∀ A ∈ Y, A ⊆ large N a.natAbs ξ
  width : ∀ A ∈ Y, |exponent N A - s| ≤ 0.0000005
  cap : s ≤ 0.61

set_option maxHeartbeats 1600000 in
theorem Region.band (q : Scale N H ξ) {s : ℝ} (w : Region N a ξ Y s) :
    Band N H a.natAbs ξ s Y := by
  have i := q.ambient (n:=0.1) (by norm_num) (by norm_num)
  constructor
  · exact w.sub
  · intro A e
    rw [log_eq q.big (large_prime q.big (w.sub _ e)).1 rfl,←mul_sub,abs_mul,abs_of_pos i.pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) (i.high.trans (by norm_num))).trans (w.width A e)
  intro A e
  have z := (large_prime q.big (w.sub _ e)).1
  have p : (0:ℝ) < H := by exact_mod_cast Nat.zero_lt_of_lt q.large
  have t : (0:ℝ) < Euler.pack A := by exact_mod_cast z.pos
  rw [Real.rpow_def_of_pos p,←Real.log_le_log_iff t (Real.exp_pos _),Real.log_exp,mul_comm,
    ←div_le_iff₀ q.pos,← r6Log]
  rw [log_eq q.big z rfl]
  exact (mul_le_mul_of_nonneg_left (by linarith only [w.cap,(abs_le.mp (w.width A e)).2] :
    exponent N A ≤ 0.7) i.pos.le).trans (mul_le_of_le_one_left (by norm_num) (i.high.trans (by norm_num)))

set_option maxHeartbeats 1600000 in
def Three (N : ℕ) (a : ℤ) (ξ lam n : ℝ) (E : ℕ → ℂ) (e : ℝ) :=
  ∀ Y J₁ J₂ s₁ s₂ s₃, Region N a ξ Y s₁ → Region N a ξ J₁ s₂ → Region N a ξ J₂ s₃ →
    (∀ q d l, Plan.Near lam s₁ q → Plan.Near lam s₂ d →
      Plan.Near lam s₃ l → Plan.Budget n q d l) →
    Holds Y J₁ J₂ (raw E) e

set_option maxHeartbeats 1600000 in
theorem all_media (hg : Center.PrimitiveGRH) (p₀ i : ℕ) (r : 0 < ξ) :
    ∀ᶠ j : ℕ in atTop, let H := (2^j:ℕ)
      ∀ N, Close N H → ∀ a : ℤ, a ≠ 0 → a.natAbs ≤ N →
      ∀ M U, H ≤ 10000000*M*U → M*U ≤ H → 0 < U →
      0.003 ≤ r6Log H U → r6Log H U ≤ 0.334 →
      ∀ c β γ, Moving.Cluster M β → Moving.Short H U W c i a γ →
      (∀ m n, β m ≠ 0 → γ n ≠ 0 → m*n < H) →
      ∀ V δ, Cover N a.natAbs ξ V δ →
      Three N a ξ (ratio N H) (r6Log H U) (fee V δ (Moving.sumError M U a β γ))
        (64*((j:ℝ)+1)^3*((H:ℝ)/Real.log H^p₀)) := by
  have t := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ)<2)
  filter_upwards [medium hg p₀ i,t.eventually (scale_event r)] with
    j m x H N z a w u M U p q b l h c β γ b₁ c₁ d V δ g Y J₁ J₂ y s k r₁ r₂ r₃ v
  have sh := x N z
  have scene : Scene N H M U a ξ Y J₁ J₂ y s k :=
    ⟨sh,z.ambient l h,p,q,b,r₁.band sh,r₂.band sh,r₃.band sh,v⟩
  have pp : 0 < Real.log H := z.pos
  exact scene.estimate g rfl (fun _ _ _ u₁ u₂ => m N ξ sh a w u M U _ _ _ u₁ u₂ c β γ b₁ c₁ d)
    (by positivity)

end
end R124.Paper.Narrow.Placement
end

-- R124Port.TensorFourier
section
namespace R124.Paper.Tensor
open Finset Filter Sift.Cube
open scoped Topology Classical
noncomputable section
variable {V X Y Z : Finset Point} {u v w : Weight} {F G : Kernel} {e a b : ℝ}
set_option maxHeartbeats 1500000 in
abbrev Pred₃ := Point → Point → Point → Prop
set_option maxHeartbeats 1500000 in
abbrev Real₃ := Point → Point → Point → ℝ
variable {P Q : Pred₃} {d l N B : ℕ} {x y z t r s : ℝ}

open Conjectures.SieveParity.KloostermanGeneralWeilBound_aux

set_option maxHeartbeats 1500000 in
def mask (P : Pred₃) (F : Kernel) : Kernel := fun A B C => if P A B C then F A B C else 0

set_option maxHeartbeats 1500000 in
def Operator (X Y Z : Finset Point) (P : Pred₃) (a : ℝ) :=
  ∀ {F e}, 0 ≤ e → Holds X Y Z F e → Holds X Y Z (mask P F) (a*e)

set_option maxHeartbeats 1500000 in
theorem Holds.congr (h : Holds X Y Z F e)
    (p : ∀ A ∈ X, ∀ B ∈ Y, ∀ C ∈ Z, F A B C = G A B C) : Holds X Y Z G e := by
  intro u v w x y z
  refine le_trans (le_of_eq (congrArg (‖·‖) (Eq.symm ?_))) (h u v w x y z)
  exact sum_congr rfl (fun A i => sum_congr rfl (fun B j => sum_congr rfl (fun C k =>
    by rw [p A i B j C k])))

variable {q : ℕ} [NeZero q]
set_option maxHeartbeats 1500000 in
def phase (i : ZMod q) (f : Point → ℕ) : Weight :=
  fun A => ZMod.stdAddChar (i * -(f A : ZMod q))

set_option maxHeartbeats 1500000 in
theorem phase_ball (i : ZMod q) (f : Point → ℕ) : Ball X (phase i f) :=
  fun _ _ => (stdAddChar_norm _).le

set_option maxHeartbeats 1500000 in
theorem ortho {m : ℕ} (h : l ≤ q) (r : m < q) :
    ∑ j : ZMod q, intervalFourier q 0 l j * ZMod.stdAddChar (j* -(m:ZMod q)) =
      if m < l then (q:ℂ) else 0 := by
  rw [← Box.count_fourier,Box.count]
  have a : ∑ i ∈ range l, (if ((0:ℤ):ZMod q) + i = - -(m:ZMod q) then (1:ℂ) else 0) =
      ∑ i ∈ range l, if i = m then (1:ℂ) else 0 := by
    refine sum_congr rfl fun i hi => ?_
    rw [Int.cast_zero,zero_add,neg_neg]
    have e : (i:ZMod q) = m ↔ i=m :=
      ⟨fun k => by simpa only [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le h),
        ZMod.val_natCast_of_lt r] using congrArg ZMod.val k,fun k => k ▸ rfl⟩
    simp only [e]
  rw [a,sum_ite_eq']
  simp only [mem_range]
  split <;> simp

set_option maxHeartbeats 1500000 in
theorem phase_eq (h : l ≤ q) (u v w : Weight) (F : Kernel)
    (f g k : Point → ℕ) (A B C : Point) (m : f A + g B + k C < q) :
    (q:ℂ) * (u A * v B * w C * mask (fun A B C => f A+g B+k C < l) F A B C) =
    ∑ j : ZMod q, intervalFourier q 0 l j *
      ((u A * phase j f A) * (v B * phase j g B) * (w C * phase j k C) * F A B C) := by
  calc
    _ = (if f A + g B + k C < l then (q:ℂ) else 0) * (u A * v B * w C * F A B C) := by
      unfold mask
      split <;> ring
    _ = _ := by
      rw [← ortho h m,sum_mul]
      refine sum_congr rfl fun j _ => ?_
      simp only [phase,Nat.cast_add,neg_add,mul_add,AddChar.map_add_eq_mul]
      ring

set_option maxHeartbeats 1500000 in
theorem fourier (h : l ≤ q) (f g k : Point → ℕ)
    (t : ∀ A ∈ X, ∀ B ∈ Y, ∀ C ∈ Z, f A+g B+k C < q) :
    Operator X Y Z (fun A B C => f A+g B+k C < l) (3+2*Real.log q) := by
  intro F e n b u v w x y z
  have E : (q:ℂ) * test X Y Z u v w (mask (fun A B C => f A+g B+k C < l) F) =
      ∑ j : ZMod q, intervalFourier q 0 l j * test X Y Z
        (fun A => u A*phase j f A) (fun B => v B*phase j g B) (fun C => w C*phase j k C) F := by
    simp only [test,mul_sum]
    rw [sum_comm (s:=univ)]
    refine sum_congr rfl fun A i => ?_
    rw [sum_comm (s:=univ)]
    refine sum_congr rfl fun B i' => ?_
    rw [sum_comm (s:=univ)]
    exact sum_congr rfl fun C j => phase_eq h u v w F f g k A B C (t A i B i' C j)
  have p : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  apply le_of_mul_le_mul_left _ p
  rw [←Complex.norm_natCast,←norm_mul,E,Complex.norm_natCast,←mul_assoc]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (intervalFourier_lone 0 _ h) n))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (b _ _ _ (x.mul (phase_ball _ _))
    (y.mul (phase_ball _ _)) (z.mul (phase_ball _ _))) (norm_nonneg _)

end
end R124.Paper.Tensor
end

-- R124Port.TensorHeight
section
namespace R124.Paper.Tensor
open Finset Filter Sift.Cube
open scoped Topology Classical
noncomputable section
variable {V X Y Z : Finset Point} {u v w : Weight} {F G : Kernel} {e a b : ℝ}
variable {P Q : Pred₃} {d l N B : ℕ} {x y z t r s : ℝ}

set_option maxHeartbeats 1500000 in
def Low (B : ℕ) (x : ℝ) : Prop :=
  ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p ≤ B ∧ q ≤ B ∧ x = Real.log p - Real.log q

variable {D : ℕ}
set_option maxHeartbeats 1500000 in
theorem Low.neg (h : Low B x) : Low B (-x) := by
  obtain ⟨p,q,l,r,i,j,u⟩ := h
  exact ⟨q,p,r,l,j,i,by rw [u,neg_sub]⟩

set_option maxHeartbeats 1500000 in
theorem Low.zero (h : 0 < B) : Low B 0 :=
  ⟨1,1,Nat.one_pos,Nat.one_pos,h,h,by rw [sub_self]⟩

set_option maxHeartbeats 1500000 in
theorem Low.one (l : 0 < d) (u : d ≤ B) : Low B (Real.log d) :=
  ⟨d,1,l,Nat.one_pos,u,l.trans_le u,by simp⟩

set_option maxHeartbeats 1500000 in
theorem Low.add (a : Low B x) (b : Low D y) : Low (B*D) (x+y) := by
  obtain ⟨p,q,l,r,i,j,u⟩ := a
  obtain ⟨m,n,v,w,k,g,f⟩ := b
  refine ⟨p*m,q*n,Nat.mul_pos l v,Nat.mul_pos r w,Nat.mul_le_mul i k,Nat.mul_le_mul j g,?_⟩
  rw [u,f,Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  ring

set_option maxHeartbeats 1500000 in
theorem Low.mul (a : Low B x) (d : ℕ) : Low (B^d) (d*x) := by
  induction d with
  | zero => simp only [pow_zero,Nat.cast_zero,zero_mul];exact Low.zero Nat.one_pos
  | succ d ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.add a

set_option maxHeartbeats 1500000 in
theorem Low.weaken (a : Low B x) (h : B ≤ D) : Low D x := by
  obtain ⟨p,q,l,r,i,j,u⟩ := a
  exact ⟨p,q,l,r,i.trans h,j.trans h,u⟩

set_option maxHeartbeats 1500000 in
theorem Low.upper (h : Low B x) : x ≤ (B:ℝ) := by
  obtain ⟨p,q,l,r,i,j,u⟩ := h
  have e := Real.log_nonneg (show 1 ≤ (q:ℝ) by exact_mod_cast r)
  linarith only [u,e,Real.log_le_sub_one_of_pos (show 0 < (p:ℝ) by positivity),
    Nat.cast_le (α:=ℝ) |>.mpr i]

set_option maxHeartbeats 1500000 in
theorem Low.gap (h : Low B x) (w : 0 < x) : 1 ≤ (B:ℝ)*x := by
  obtain ⟨p,q,l,r,i,j,u⟩ := h
  have y : q < p := Nat.cast_lt (α:=ℝ) |>.mp
    ((Real.log_lt_log_iff (by positivity) (by positivity)).mp (by linarith only [u,w]))
  have e : (q:ℝ)+1 ≤ p := by exact_mod_cast y
  have d := Real.log_le_sub_one_of_pos (show (0:ℝ) < (q:ℝ)/p by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at d
  have f := mul_le_mul_of_nonneg_right d (show 0 ≤ (p:ℝ) by positivity)
  rw [sub_mul _ (1:ℝ),div_mul_cancel₀ _ (by positivity),one_mul] at f
  exact le_trans (b:=(p:ℝ)*x) (by rw [u];nlinarith only [e,f])
    (mul_le_mul_of_nonneg_right (by exact_mod_cast i) w.le)

set_option maxHeartbeats 1500000 in
def digit (B : ℕ) (x : ℝ) := ⌊4*(B:ℝ)^6*(x+B)⌋₊

set_option maxHeartbeats 1500000 in
theorem Low.digit_bounds (h : Low B x) :
    (digit B x:ℝ) ≤ 4*(B:ℝ)^6*(x+B) ∧
    4*(B:ℝ)^6*(x+B) < digit B x + (1:ℝ) := by
  have t : 0 ≤ x+(B:ℝ) := by linarith only [h.neg.upper]
  exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

set_option maxHeartbeats 1500000 in
theorem Low.digit_cap (h : Low B x) :
    digit B x ≤ 8*B^7 := by
  have l := mul_le_mul_of_nonneg_left h.upper (by positivity : 0 ≤ (B:ℝ)^6)
  have r : (digit B x:ℝ) ≤ 8*(B:ℝ)^7 := by nlinarith only [l,h.digit_bounds.1]
  exact_mod_cast r

set_option maxHeartbeats 1500000 in
theorem compare_digits {u v w : ℝ} (i : Low B x) (j : Low B y) (k : Low B z)
    (a : Low B u) (b : Low B v) (c : Low B w) (h : x+y+z < u+v+w) :
    digit B x + digit B y + digit B z < digit B u + digit B v + digit B w := by
  have t := (((a.add b).add c).add ((i.add j).add k).neg).gap
    (by linarith only [h])
  simp only [Nat.cast_mul] at t
  apply Nat.cast_lt (α:=ℝ) |>.mp
  simp only [Nat.cast_add]
  linarith only [t,i.digit_bounds.1,j.digit_bounds.1,k.digit_bounds.1,
    a.digit_bounds.2,b.digit_bounds.2,c.digit_bounds.2]

end
end R124.Paper.Tensor
end

-- R124Port.TensorOrder
section
namespace R124.Paper.Tensor
open Finset Filter Sift.Cube
open scoped Topology Classical
noncomputable section
variable {V X Y Z : Finset Point} {u v w : Weight} {F G : Kernel} {e a b : ℝ}
variable {P Q : Pred₃} {d l N B : ℕ} {x y z t r s : ℝ}

set_option maxHeartbeats 1500000 in
theorem Operator.congr (h : Operator X Y Z P a)
    (c : ∀ A ∈ X, ∀ B ∈ Y, ∀ C ∈ Z, P A B C ↔ Q A B C) : Operator X Y Z Q a := by
  intro F e r f
  exact (h r f).congr (fun _ i _ j _ k => by simp only [mask,c _ i _ j _ k])

set_option maxHeartbeats 1500000 in
theorem Operator.weaken (h : Operator X Y Z P a) (c : a ≤ b) : Operator X Y Z P b :=
  fun r f => (h r f).weaken (mul_le_mul_of_nonneg_right c r)

set_option maxHeartbeats 1500000 in
theorem Operator.and (h : Operator X Y Z P a) (t : Operator X Y Z Q b) (v : 0 ≤ b) :
    Operator X Y Z (fun i j k => P i j k ∧ Q i j k) (a*b) := by
  intro F e r f
  rw [mul_assoc]
  refine (h (mul_nonneg v r) (t r f)).congr (fun i _ j _ k _ => ?_)
  by_cases c : P i j k <;> simp [mask,c]

set_option maxHeartbeats 1500000 in
theorem Operator.neg (h : Operator X Y Z P a) :
    Operator X Y Z (fun i j k => ¬ P i j k) (1+a) := by
  intro F e r f u v w x y z
  have c : test X Y Z u v w (mask (fun i j k => ¬ P i j k) F) =
      test X Y Z u v w F - test X Y Z u v w (mask P F) := by
    simp only [test,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    by_cases p : P i j k <;> simp [mask,p]
  rw [c,add_mul,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add (f u v w x y z) (h r f u v w x y z))

set_option maxHeartbeats 1500000 in
theorem Operator.const (p : Prop) : Operator X Y Z (fun _ _ _ => p) 1 := by
  intro F e r f
  rw [one_mul]
  by_cases t : p
  · exact f.congr (fun A _ B _ C _ => by simp [mask,t])
  exact Holds.empty r fun A _ B _ C _ => by simp [mask,t]

set_option maxHeartbeats 1500000 in
theorem select_cut {ι : Type*} (s : Finset ι) (p : ι → Prop) (f : ι → ℕ)
    (q : ℕ) (h : ∀ i ∈ s, f i < q)
    (d : ∀ i ∈ s, p i → ∀ j ∈ s, ¬ p j → f i < f j) :
    ∃ l ≤ q, ∀ i ∈ s, f i < l ↔ p i := by
  by_cases b : (s.filter p).Nonempty
  · obtain ⟨m,r,w⟩ := exists_max_image _ f b
    have c := mem_filter.mp r
    refine ⟨f m + 1,h _ c.1,fun i a => ⟨fun v => ?_,fun v => Nat.lt_succ_of_le
      (w i (mem_filter.mpr ⟨a,v⟩))⟩⟩
    by_contra u
    exact (Nat.not_lt_of_le (Nat.le_of_lt_succ v)) (d m c.1 c.2 i a u)
  exact ⟨0,Nat.zero_le _,fun i a => ⟨fun t => False.elim (Nat.not_lt_zero _ t),
    fun v => False.elim (b ⟨i,mem_filter.mpr ⟨a,v⟩⟩)⟩⟩

set_option maxHeartbeats 1500000 in
def modulus (B : ℕ) := 32*B^7

set_option maxHeartbeats 1500000 in
theorem isolate (n : 0 < B) (f g k : Point → ℝ)
    (i : ∀ A ∈ X, Low B (f A)) (j : ∀ A ∈ Y, Low B (g A)) (l : ∀ A ∈ Z, Low B (k A))
    (order : ∀ A ∈ X, ∀ D ∈ Y, ∀ C ∈ Z, P A D C →
      ∀ A' ∈ X, ∀ D' ∈ Y, ∀ C' ∈ Z, ¬ P A' D' C' →
      f A+g D+k C < f A'+g D'+k C') :
    Operator X Y Z P (3+2*Real.log (modulus B)) := by
  have : NeZero (modulus B) := ⟨by unfold modulus;positivity⟩
  let val (t : Point × Point × Point) :=
    digit B (f t.1)+digit B (g t.2.1)+digit B (k t.2.2)
  let pred (t : Point × Point × Point) := P t.1 t.2.1 t.2.2
  have small : ∀ t ∈ X ×ˢ Y ×ˢ Z, val t < modulus B := by
    rintro ⟨A,D,C⟩ h
    simp only [mem_product] at h
    have p : 0 < B^7 := by positivity
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (i A h.1).digit_cap
      (j D h.2.1).digit_cap) (l C h.2.2).digit_cap) (by unfold modulus;omega)
  obtain ⟨s,u,y⟩ := select_cut _ pred val _ small (by
    rintro ⟨A,D,C⟩ h p ⟨U,V,W⟩ h' r
    simp only [mem_product] at h h'
    exact compare_digits (i A h.1) (j D h.2.1) (l C h.2.2)
      (i U h'.1) (j V h'.2.1) (l W h'.2.2)
      (order _ h.1 _ h.2.1 _ h.2.2 p _ h'.1 _ h'.2.1 _ h'.2.2 r))
  intro F e pe he
  exact Operator.congr (Q:=P) (fourier (X:=X) (Y:=Y) (Z:=Z) u (digit B ∘ f) (digit B ∘ g) (digit B ∘ k) (fun A m D o C b =>
    small (A,D,C) (by simp [m,o,b])))
    (fun A m D o C b => y (A,D,C) (by simp [m,o,b])) pe he

end
end R124.Paper.Tensor
end

-- R124Port.TensorLinear
section
namespace R124.Paper.Tensor
open Finset Filter Sift.Cube
open scoped Topology Classical
noncomputable section
variable {V X Y Z : Finset Point} {u v w : Weight} {F G : Kernel} {e a b : ℝ}
variable {P Q : Pred₃} {d l N B : ℕ} {x y z t r s : ℝ}

variable {L : ℝ} {m n c k : ℕ} {φ : Point → Point → Point → (ℕ → ℝ)} {α β : Real₃}

set_option maxHeartbeats 1500000 in
def Linear (N : ℕ) (X Y Z : Finset Point) (L : ℝ) (d m : ℕ) (α : Real₃) : Prop :=
  ∃ f g k : Point → ℝ, ∃ a : ℝ,
    (∀ i ∈ X, Low (N^d) (f i)) ∧ (∀ i ∈ Y, Low (N^d) (g i)) ∧
    (∀ i ∈ Z, Low (N^d) (k i)) ∧
    ∀ i ∈ X, ∀ j ∈ Y, ∀ l ∈ Z, (m:ℝ)*L*α i j l = f i+g j+k l+a

set_option maxHeartbeats 1500000 in
theorem Linear.neg (h : Linear N X Y Z L d m α) :
    Linear N X Y Z L d m (fun i j l => -(α i j l)) := by
  obtain ⟨f,g,k,a,h,y,z,c⟩ := h
  exact ⟨-f,-g,-k,-a,fun _ r => (h _ r).neg,fun _ r => (y _ r).neg,
    fun _ r => (z _ r).neg,fun _ i _ j _ l => by
      simp only [Pi.neg_apply,mul_neg,c _ i _ j _ l];ring⟩

set_option maxHeartbeats 1500000 in
theorem Linear.const (a : ℝ) : Linear N X Y Z L 0 1 (fun _ _ _ => a) := by
  have r : Low (N^0) 0 := Low.zero (by simp)
  exact ⟨fun _ => 0,fun _ => 0,fun _ => 0,L*a,fun _ _ => r,fun _ _ => r,fun _ _ => r,
    fun _ _ _ _ _ _ => by simp⟩

set_option maxHeartbeats 1500000 in
theorem Linear.scale (h : Linear N X Y Z L d m α) (s : ℕ) :
    Linear N X Y Z L (d*s) m (fun i j l => s*α i j l) := by
  obtain ⟨f,g,k,a,h,y,z,c⟩ := h
  refine ⟨fun i => s*f i,fun i => s*g i,fun i => s*k i,s*a,?_,?_,?_,?_⟩
  · intro i r;rw [pow_mul];exact (h i r).mul s
  · intro i r;rw [pow_mul];exact (y i r).mul s
  · intro i r;rw [pow_mul];exact (z i r).mul s
  intro i u j v l w
  linarith only [congrArg (fun t : ℝ => (s:ℝ)*t) (c i u j v l w)]

set_option maxHeartbeats 1500000 in
theorem Linear.div (h : Linear N X Y Z L d m α) (u : 0 < n) :
    Linear N X Y Z L d (m*n) (fun i j l => α i j l/n) := by
  obtain ⟨f,g,k,a,h,y,z,c⟩ := h
  refine ⟨f,g,k,a,h,y,z,?_⟩
  intro i o j v l w
  rw [←c i o j v l w,Nat.cast_mul]
  field_simp

set_option maxHeartbeats 1500000 in
theorem Linear.add (h : Linear N X Y Z L d m α) (r : Linear N X Y Z L c n β) :
    Linear N X Y Z L (d*n+c*m) (m*n) (fun i j l => α i j l+β i j l) := by
  obtain ⟨f,g,k,a,h,y,z,t⟩ := h.scale n
  obtain ⟨f',g',k',a',h',y',z',t'⟩ := r.scale m
  have p : ∀ x y, Low (N^(d*n)) x → Low (N^(c*m)) y → Low (N^(d*n+c*m)) (x+y) :=
    fun _ _ i j => by rw [pow_add];exact i.add j
  refine ⟨f+f',g+g',k+k',a+a',fun i u => p _ _ (h i u) (h' i u),
    fun i u => p _ _ (y i u) (y' i u),fun i u => p _ _ (z i u) (z' i u),?_⟩
  intro i u j v l w
  simp only [Pi.add_apply,Nat.cast_mul]
  linarith only [t i u j v l w,t' i u j v l w]

set_option maxHeartbeats 1500000 in
def loss (N : ℕ) : ℝ := 100+Real.log N

set_option maxHeartbeats 1500000 in
theorem loss_min (h : 0 < N) : 100 ≤ loss N := le_add_of_nonneg_right
  (Real.log_nonneg (by exact_mod_cast h))

set_option maxHeartbeats 1500000 in
theorem loss_cap (h : 0 < N) (d : ℕ) :
    3+2*Real.log (modulus (N^d)) ≤ loss N^(d+2) := by
  have r : (0:ℝ) < N := by exact_mod_cast h
  have p : (1:ℝ) ≤ loss N := le_trans (by norm_num) (loss_min h)
  have g := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast h)
  have lt : 0 ≤ loss N := by linarith only [p]
  have y : (d:ℝ)+1 ≤ loss N^d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ,Nat.cast_succ]
      have t := mul_le_mul ih (loss_min h) (by norm_num) (pow_nonneg lt d)
      linarith only [t,Nat.cast_nonneg (α:=ℝ) d]
  rw [pow_add]
  refine le_trans (b:=((d:ℝ)+1)*(loss N)^2) ?_ (mul_le_mul_of_nonneg_right y (sq_nonneg _))
  unfold modulus loss
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow]
  norm_num
  have u := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
  nlinarith only [u,g,sq_nonneg (Real.log N),Nat.cast_nonneg (α:=ℝ) d,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) g,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sq_nonneg (Real.log N))]

end
end R124.Paper.Tensor
end

-- R124Port.TensorLogic
section
namespace R124.Paper.Tensor
open Finset Filter Sift.Cube
open scoped Topology Classical
noncomputable section
variable {V X Y Z : Finset Point} {u v w : Weight} {F G : Kernel} {e a b : ℝ}
variable {P Q : Pred₃} {d l N B : ℕ} {x y z t r s : ℝ}

variable {L : ℝ} {m n c k : ℕ} {φ : Point → Point → Point → (ℕ → ℝ)} {α β : Real₃}
variable {f g : (ℕ → ℝ) → ℝ} {p q : (ℕ → ℝ) → Prop}

set_option maxHeartbeats 1500000 in
def Coordinates (N : ℕ) (X Y Z : Finset Point) (L : ℝ)
    (φ : Point → Point → Point → (ℕ → ℝ)) :=
  ∀ i, Linear N X Y Z L 1 1 (fun A B C => φ A B C i)

set_option maxHeartbeats 1500000 in
def Tame (p : (ℕ → ℝ) → Prop) :=
  ∃ d : ℕ, ∀ {N : ℕ}, 0 < N → ∀ {X Y Z L φ}, 0 < L → Coordinates N X Y Z L φ →
    Operator X Y Z (fun A B C => p (φ A B C)) (loss N^d)

set_option maxHeartbeats 1500000 in
def Straight (f : (ℕ → ℝ) → ℝ) :=
  ∃ d m : ℕ, 0 < m ∧ ∀ {N X Y Z L φ}, Coordinates N X Y Z L φ →
    Linear N X Y Z L d m (fun A B C => f (φ A B C))

set_option maxHeartbeats 1500000 in
theorem Tame.const (p : Prop) : Tame (fun _ => p) := by
  refine ⟨0,?_⟩
  intro N h X Y Z L φ l u
  rw [pow_zero]
  exact Operator.const p

set_option maxHeartbeats 1500000 in
theorem Tame.neg (h : Tame p) : Tame (fun i => ¬ p i) := by
  obtain ⟨d,t⟩ := h
  refine ⟨d+1,?_⟩
  intro N h X Y Z L φ l u F e r s
  have v := loss_min h
  have w := one_le_pow₀ (show 1 ≤ loss N by linarith only [v]) (n:=d)
  apply Operator.weaken (Operator.neg (t h l u)) _ r s
  rw [pow_succ]
  nlinarith only [v,w]

set_option maxHeartbeats 1500000 in
theorem Tame.and (h : Tame p) (r : Tame q) : Tame (fun i => p i ∧ q i) := by
  obtain ⟨d,t⟩ := h
  obtain ⟨j,w⟩ := r
  refine ⟨d+j,?_⟩
  intro N n X Y Z L φ l u F e r s
  rw [pow_add]
  have b := loss_min n
  exact Operator.and (t n l u) (w n l u) (pow_nonneg (by linarith only [b]) j) r s

set_option maxHeartbeats 1500000 in
theorem Tame.congr (h : Tame p) (y : ∀ x, p x ↔ q x) : Tame q :=
  (show p=q from funext (fun x => propext (y x))) ▸ h

set_option maxHeartbeats 1500000 in
theorem Tame.or (h : Tame p) (r : Tame q) : Tame (fun i => p i ∨ q i) :=
  (h.neg.and r.neg).neg.congr (fun _ => by tauto)

set_option maxHeartbeats 1500000 in
theorem Tame.cond {r : (ℕ → ℝ) → Prop} (h : Tame p) (s : Tame q) (t : Tame r) :
    Tame (fun i => if p i then q i else r i) :=
  ((h.and s).or (h.neg.and t)).congr (fun i => by by_cases v : p i <;> simp [v])

set_option maxHeartbeats 1500000 in
theorem Straight.const (a : ℝ) : Straight (fun _ => a) :=
  ⟨0,1,by decide,fun _ => Linear.const a⟩

set_option maxHeartbeats 1500000 in
theorem Straight.coord (i : ℕ) : Straight (fun x => x i) :=
  ⟨1,1,by decide,fun t => t i⟩

set_option maxHeartbeats 1500000 in
theorem Straight.add (h : Straight f) (r : Straight g) : Straight (fun i => f i+g i) := by
  obtain ⟨d,m,v,a⟩ := h
  obtain ⟨c,n,w,b⟩ := r
  exact ⟨d*n+c*m,m*n,Nat.mul_pos v w,fun k => (a k).add (b k)⟩

set_option maxHeartbeats 1500000 in
theorem Straight.neg (h : Straight f) : Straight (fun i => -f i) := by
  obtain ⟨d,m,v,a⟩ := h
  exact ⟨d,m,v,fun k => (a k).neg⟩

set_option maxHeartbeats 1500000 in
theorem Straight.scale (h : Straight f) (s : ℕ) : Straight (fun i => s*f i) := by
  obtain ⟨d,m,v,a⟩ := h
  exact ⟨d*s,m,v,fun k => (a k).scale s⟩

set_option maxHeartbeats 1500000 in
theorem Straight.div (h : Straight f) (u : 0 < n) : Straight (fun i => f i/n) := by
  obtain ⟨d,m,v,a⟩ := h
  exact ⟨d,m*n,Nat.mul_pos v u,fun k => (a k).div u⟩

set_option maxHeartbeats 1500000 in
theorem Straight.zero_lt (h : Straight f) : Tame (fun i => f i < 0) := by
  obtain ⟨d,m,v,a⟩ := h
  refine ⟨d+2,?_⟩
  intro N n X Y Z L φ l u F e r s
  obtain ⟨f',g',k',c,b,z,w,y⟩ := a u
  have q : 0 < (m:ℝ)*L := by positivity
  apply Operator.weaken _ (loss_cap n d) r s
  refine fun {F e} t x => isolate (by positivity) f' g' k' b z w ?_ t x
  intro A i B j C k r A' i' B' j' C' k' p
  have b := mul_lt_mul_of_pos_left (r.trans_le (le_of_not_gt p)) q
  rw [y A i B j C k,y A' i' B' j' C' k'] at b
  exact lt_of_add_lt_add_right b

set_option maxHeartbeats 1500000 in
theorem Straight.lt (h : Straight f) (r : Straight g) : Tame (fun i => f i < g i) :=
  (h.add r.neg).zero_lt.congr (fun i => by simp only [←sub_eq_add_neg,sub_neg])

end
end R124.Paper.Tensor
end

-- R124Port.TensorPiece
section
namespace R124.Paper.Tensor
open Finset Filter Sift.Cube
open scoped Topology Classical
noncomputable section
variable {V X Y Z : Finset Point} {u v w : Weight} {F G : Kernel} {e a b : ℝ}
variable {P Q : Pred₃} {d l N B : ℕ} {x y z t r s : ℝ}

variable {L : ℝ} {m n c k : ℕ} {φ : Point → Point → Point → (ℕ → ℝ)} {α β : Real₃}
variable {f g : (ℕ → ℝ) → ℝ} {p q : (ℕ → ℝ) → Prop}

set_option maxHeartbeats 1500000 in
inductive Piece : ((ℕ → ℝ) → ℝ) → Prop
  | base {f : (ℕ → ℝ) → ℝ} (s : Straight f) : Piece f
  | cond {p : (ℕ → ℝ) → Prop} {f g : (ℕ → ℝ) → ℝ} (r : Tame p) (a : Piece f) (b : Piece g) :
      Piece (fun i => if p i then f i else g i)

set_option maxHeartbeats 1500000 in
theorem Piece.const (a : ℝ) : Piece (fun _ => a) := .base (.const a)
set_option maxHeartbeats 1500000 in
theorem Piece.coord (i : ℕ) : Piece (fun x => x i) := .base (.coord i)
set_option maxHeartbeats 1500000 in
theorem Piece.congr (h : Piece f) (u : ∀ i, f i = g i) : Piece g := funext u ▸ h

set_option maxHeartbeats 1500000 in
theorem Piece.add (h : Piece f) (r : Piece g) : Piece (fun i => f i+g i) := by
  induction h with
  | base a =>
    induction r with
    | base b => exact .base (a.add b)
    | cond p _ _ i j => exact (Piece.cond p i j).congr (fun _ => by dsimp only; split <;> rfl)
  | cond p _ _ i j => exact (Piece.cond p i j).congr (fun _ => by dsimp only; split <;> rfl)

set_option maxHeartbeats 1500000 in
theorem Piece.neg (h : Piece f) : Piece (fun i => -f i) := by
  induction h with
  | base a => exact .base a.neg
  | cond p _ _ i j => exact (Piece.cond p i j).congr (fun _ => by dsimp only; split <;> rfl)

set_option maxHeartbeats 1500000 in
theorem Piece.sub (h : Piece f) (r : Piece g) : Piece (fun i => f i-g i) :=
  (h.add r.neg).congr (fun _ => by rw [sub_eq_add_neg])

set_option maxHeartbeats 1500000 in
theorem Piece.scale (h : Piece f) (s : ℕ) : Piece (fun i => s*f i) := by
  induction h with
  | base a => exact .base (a.scale s)
  | cond p _ _ i j => exact (Piece.cond p i j).congr (fun _ => by dsimp only; split <;> rfl)

set_option maxHeartbeats 1500000 in
theorem Piece.div (h : Piece f) (u : 0 < n) : Piece (fun i => f i/n) := by
  induction h with
  | base a => exact .base (a.div u)
  | cond p _ _ i j => exact (Piece.cond p i j).congr (fun _ => by dsimp only; split <;> rfl)

set_option maxHeartbeats 1500000 in
theorem Piece.lt (h : Piece f) (r : Piece g) : Tame (fun i => f i < g i) := by
  induction h with
  | base a =>
    induction r with
    | base b => exact a.lt b
    | cond p _ _ i j => exact (Tame.cond p i j).congr (fun _ => by dsimp only; split <;> rfl)
  | cond p _ _ i j => exact (Tame.cond p i j).congr (fun _ => by dsimp only; split <;> rfl)

set_option maxHeartbeats 1500000 in
theorem Piece.le (h : Piece f) (r : Piece g) : Tame (fun i => f i ≤ g i) :=
  (r.lt h).neg.congr (fun _ => not_lt)

set_option maxHeartbeats 1500000 in
theorem Piece.min (h : Piece f) (r : Piece g) : Piece (fun i => min (f i) (g i)) :=
  (Piece.cond (h.le r) h r).congr (fun _ => by simp [min_def])

set_option maxHeartbeats 1500000 in
theorem Piece.twice (h : Piece f) : Piece (fun i => 2*f i) :=
  (h.scale 2).congr (fun _ => by norm_num)

set_option maxHeartbeats 1500000 in
theorem Piece.half (h : Piece f) : Piece (fun i => f i/2) :=
  (h.div (n:=2) (by decide)).congr (fun _ => by norm_num)

set_option maxHeartbeats 1500000 in
theorem Piece.sum {ι : Type*} {s : Finset ι} {a : ι → (ℕ → ℝ) → ℝ}
    (h : ∀ i ∈ s, Piece (a i)) : Piece (fun x => ∑ i ∈ s, a i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using Piece.const 0
  | @insert i s e ih =>
    exact ((h i (mem_insert_self i s)).add (ih (fun j n => h j (mem_insert_of_mem n)))).congr
      (fun _ => (sum_insert e).symm)

set_option maxHeartbeats 1500000 in
theorem Tame.all {ι : Type*} {s : Finset ι} {a : ι → (ℕ → ℝ) → Prop}
    (h : ∀ i ∈ s, Tame (a i)) : Tame (fun x => ∀ i ∈ s, a i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using Tame.const True
  | @insert i s e ih =>
    exact ((h i (mem_insert_self i s)).and (ih (fun j n => h j (mem_insert_of_mem n)))).congr
      (fun _ => by simp)

end
end R124.Paper.Tensor
end

-- R124Port.PathsLogic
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
variable {G P : Point} {a : ℤ} {I J S : Finset ℕ} {x : ℕ → ℝ}
variable {Y Z V J₁ J₂ J₃ : Finset Point} {u v : Point → ℝ} {β γ : ℕ → ℝ} {p₀ i : ℕ}
variable {e : ℝ} {E : ℕ → ℂ} {δ : Point → ℝ}
open Tensor
variable {j : ℕ} {s₁ s₂ s₃ : ℝ}

variable {r d m : ℕ} {x₁ x₂ x₃ : ℝ} {v₁ v₂ v₃ : (ℕ → ℝ) → ℝ}

set_option maxHeartbeats 1600000 in
abbrev StreamR := ℕ → ℝ

set_option maxHeartbeats 1600000 in
theorem level_piece (h : Piece v₁) : Piece (fun x => Plan.v (v₁ x)) := by
  have u := ((Piece.const 1).add h).half
  have y : Piece (fun x => (37:ℝ)*v₁ x/20) :=
    ((h.scale 37).div (n:=20) (by decide)).congr (by intro;norm_num)
  exact (u.min ((Piece.const (4803/5000)).sub y)).congr (fun x => by unfold Plan.v;congr 2)

set_option maxHeartbeats 1600000 in
theorem choose_tame (a : Piece v₁) (b : Piece v₂) (c : Piece v₃) :
    Tame (fun x => choose (v₁ x) (v₂ x) (v₃ x)) := by
  have w := b.add c
  have t := level_piece w
  exact ((Piece.const (3/50)).le w).and ((w.le (.const (2/9))).and
    (((level_piece a).lt t).and (((((a.twice.add b).add c).add (.const (2*ρ))).le t))))

set_option maxHeartbeats 1600000 in
theorem old_piece (a : Piece v₁) : Piece (fun x => old (v₁ x)) :=
  (((Piece.const 1).sub a).half.sub (.const ρ))

set_option maxHeartbeats 1600000 in
theorem reassigned_piece (a : Piece v₁) (b : Piece v₂) (c : Piece v₃) :
    Piece (fun x => reassigned (v₁ x) (v₂ x) (v₃ x)) :=
  ((((Piece.cond (choose_tame a b c) (level_piece (b.add c))
    (level_piece a)).sub (.const ρ)).sub a).sub b).sub c

set_option maxHeartbeats 1600000 in
theorem active_tame (a : Piece v₁) (b : Piece v₂) (k : Bool) :
    Tame (fun x => active k (v₁ x) (v₂ x)) := by
  cases k
  · exact b.twice.lt a
  exact b.le a

set_option maxHeartbeats 1600000 in
def off {ι : Type} (m : ℕ) (x : ℕ → ι) := fun i => x (m+i)

set_option maxHeartbeats 1600000 in
def scan : ℕ → Bool → ℝ → ℝ → StreamR → Prop
  | 0,k,y,R,_ => active k R y
  | i+1,k,y,R,x => active k R y ∧ x 0 < y ∧ scan i (!k) (x 0) (R-x 0) (off 1 x)

set_option maxHeartbeats 1600000 in
theorem scan_tame (i : ℕ) (k : Bool) (a : Piece v₁) (b : Piece v₂)
    (u : StreamR → StreamR) (h : ∀ j, Piece (fun x => u x j)) :
    Tame (fun x => scan i k (v₁ x) (v₂ x) (u x)) := by
  induction i generalizing k v₁ v₂ u with
  | zero => exact active_tame b a k
  | succ i ih =>
    exact (active_tame b a k).and (((h 0).lt a).and
      (ih _ (h 0) (b.sub (h 0)) (fun x => off 1 (u x)) (fun j => h (1+j))))

set_option maxHeartbeats 1600000 in
def guard (r : ℕ) (α : ℝ) (x : StreamR) : Prop :=
  4 ≤ r ∧ 1/2-6*α < ∑ i ∈ range r, x i ∧ (∑ i ∈ range r, x i) ≤ 299/500-ρ

set_option maxHeartbeats 1600000 in
theorem guard_tame (r : ℕ) (α : ℝ) : Tame (guard r α) := by
  have t := Piece.sum (s:=range r) (a:=fun i (x : StreamR) => x i) (fun i _ => .coord i)
  exact (Tame.const (4 ≤ r)).and (((Piece.const (1/2-6*α)).lt t).and (t.le (.const (299/500-ρ))))

set_option maxHeartbeats 1600000 in
def single (i : ℕ) (y : ℝ) (s : StreamR) : Prop :=
  η < s 0 ∧ s 0 ≤ y ∧ scan i false (s 0) (old (s 0)) (off 1 s)

set_option maxHeartbeats 1600000 in
def triple (i : ℕ) (s : StreamR) : Prop :=
  η < s 0 ∧ s 1 < s 0 ∧ s 2 < s 1 ∧
    scan i false (s 2) (reassigned (s 0) (s 1) (s 2)) (off 3 s)

set_option maxHeartbeats 1600000 in
theorem single_tame (i : ℕ) (y : ℝ) : Tame (single i y) :=
  ((Piece.const η).lt (.coord 0)).and (((Piece.coord 0).le (.const y)).and
    (scan_tame i false (.coord 0) (old_piece (.coord 0)) (off 1) (fun j => .coord (1+j))))

set_option maxHeartbeats 1600000 in
theorem triple_tame (i : ℕ) : Tame (triple i) :=
  ((Piece.const η).lt (.coord 0)).and (((Piece.coord 1).lt (.coord 0)).and
    (((Piece.coord 2).lt (.coord 1)).and
      (scan_tame i false (.coord 2) (reassigned_piece (.coord 0) (.coord 1) (.coord 2))
        (off 3) (fun j => .coord (3+j)))))

end
end R124.Paper.Narrow.Placement
end

-- R124Port.PathsWords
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
variable {G P : Point} {a : ℤ} {I J S : Finset ℕ} {x : ℕ → ℝ}
variable {Y Z V J₁ J₂ J₃ : Finset Point} {u v : Point → ℝ} {β γ : ℕ → ℝ} {p₀ i : ℕ}
variable {e : ℝ} {E : ℕ → ℂ} {δ : Point → ℝ}
open Tensor
variable {j : ℕ} {s₁ s₂ s₃ : ℝ}

variable {r d m : ℕ} {x₁ x₂ x₃ : ℝ} {v₁ v₂ v₃ : (ℕ → ℝ) → ℝ}
variable {D : Finset ℕ} {b c w w' : ℕ → ℕ} {ϕ : StreamR → Prop}

set_option maxHeartbeats 1600000 in
abbrev Word := ℕ → ℕ

set_option maxHeartbeats 1600000 in
def link (p : ℕ) (w : Word) : Word
  | 0 => p
  | i+1 => w i

set_option maxHeartbeats 1600000 in
def words (P : Point) : ℕ → Finset Word
  | 0 => {0}
  | i+1 => (P ×ˢ words P i).image (fun b => link b.1 b.2)

set_option maxHeartbeats 1600000 in
def marks (r : ℕ) (w : Word) := (range r).image w
set_option maxHeartbeats 1600000 in
def logs (N : ℕ) (w : Word) := fun i => loc N (w i)

set_option maxHeartbeats 1600000 in
theorem off_link (p : ℕ) (w : Word) : off 1 (link p w) = w := by
  funext i
  rw [off,Nat.add_comm,link]

set_option maxHeartbeats 1600000 in
theorem words_succ {ι : Type*} [AddCommMonoid ι] (P : Point) (i : ℕ) (a : Word → ι) :
    ∑ w ∈ words P (i+1), a w = ∑ p ∈ P, ∑ u ∈ words P i, a (link p u) := by
  have e : Function.Injective (fun b : ℕ × Word => link b.1 b.2) := by
    rintro ⟨p,w⟩ ⟨q,u⟩ v
    change link p w = link q u at v
    have t : p=q := congrFun v 0
    exact Prod.ext t (show w = u from by simpa only [off_link] using congrArg (off 1) v)
  rw [words,sum_image e.injOn,sum_product]

set_option maxHeartbeats 1600000 in
theorem marks_succ (p i : ℕ) (w : Word) : marks (i+1) (link p w) = insert p (marks i w) := by
  ext q
  simp only [marks,mem_image,mem_range,mem_insert]
  constructor
  · rintro ⟨j,y,v⟩
    cases j with
    | zero => exact .inl v.symm
    | succ j => exact .inr ⟨j,by omega,v⟩
  rintro (rfl|⟨j,y,v⟩)
  · exact ⟨0,by omega,rfl⟩
  exact ⟨j+1,by omega,v⟩

set_option maxHeartbeats 1600000 in
theorem logs_link (N p : ℕ) (w : Word) :
    off 1 (logs N (link p w)) = logs N w := by
  funext i
  simp only [off,logs,Nat.add_comm 1 i,link]

set_option maxHeartbeats 1600000 in
theorem logs_link3 (N p q l : ℕ) (w : Word) :
    off 3 (logs N (link p (link q (link l w)))) = logs N w := by
  funext i
  simp only [off,logs,Nat.add_comm 3 i]
  rfl

set_option maxHeartbeats 1600000 in
theorem words_mem :
    w ∈ words P r ↔ (∀ i < r, w i ∈ P) ∧ ∀ i, r ≤ i → w i = 0 := by
  induction r generalizing w with
  | zero =>
    simp only [words,mem_singleton,not_lt_zero,IsEmpty.forall_iff,implies_true,true_and,
      zero_le]
    exact ⟨fun h => by simp [h],fun h => funext fun i => h i trivial⟩
  | succ r ih =>
    rw [words,mem_image]
    constructor
    · rintro ⟨⟨p,u⟩,m,rfl⟩
      obtain ⟨y,h⟩ := mem_product.mp m
      obtain ⟨a,b⟩ := ih.mp h
      constructor
      · intro i v
        cases i with
        | zero => exact y
        | succ i => exact a i (by omega)
      intro i v
      cases i with
      | zero => omega
      | succ i => exact b i (by omega)
    rintro ⟨a,b⟩
    let u := fun i => w (i+1)
    refine ⟨(w 0,u),mem_product.mpr ⟨a 0 (by omega),
      ih.mpr ⟨fun i t => a (i+1) (by omega),fun i t => b (i+1) (by omega)⟩⟩,?_⟩
    funext i
    cases i <;> rfl

set_option maxHeartbeats 1600000 in
theorem marks_sub (h : w ∈ words P r) : marks r w ⊆ P := by
  intro i v
  obtain ⟨j,a,rfl⟩ := mem_image.mp v
  exact (words_mem.mp h).1 _ (mem_range.mp a)

end
end R124.Paper.Narrow.Placement
end

-- R124Port.PathsOrder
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
variable {G P : Point} {a : ℤ} {I J S : Finset ℕ} {x : ℕ → ℝ}
variable {Y Z V J₁ J₂ J₃ : Finset Point} {u v : Point → ℝ} {β γ : ℕ → ℝ} {p₀ i : ℕ}
variable {e : ℝ} {E : ℕ → ℂ} {δ : Point → ℝ}
open Tensor
variable {j : ℕ} {s₁ s₂ s₃ : ℝ}

variable {r d m : ℕ} {x₁ x₂ x₃ : ℝ} {v₁ v₂ v₃ : (ℕ → ℝ) → ℝ}
variable {D : Finset ℕ} {b c w w' : ℕ → ℕ} {ϕ : StreamR → Prop}

set_option maxHeartbeats 1600000 in
def Desc {ι : Type} [Preorder ι] (r : ℕ) (w : ℕ → ι) := ∀ j, j+1 < r → w (j+1) < w j

set_option maxHeartbeats 1600000 in
theorem desc_from {ι : Type} [Preorder ι] {w : ℕ → ι} (h : Desc r w) :
    StrictAntiOn w ↑(range r) := by
  intro i m j l y
  have v := mem_range.mp l
  clear l m
  induction j with
  | zero => omega
  | succ j ih =>
    have t := h j v
    by_cases z : i=j
    · rwa [z]
    exact lt_trans t (ih (by omega) (by omega))

set_option maxHeartbeats 1600000 in
theorem scan_desc {v : StreamR} (h : scan r k y R v) :
    ∀ j, j < r → v j < (if j = 0 then y else v (j-1)) := by
  induction r generalizing k y R v with
  | zero => intro;omega
  | succ r ih =>
    rw [scan] at h
    intro j e
    cases j with
    | zero => simpa using h.2.1
    | succ j =>
      have t := ih h.2.2 j (by omega)
      simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
      rw [off,Nat.add_comm] at t
      split at t
      · next u => rwa [u] at t ⊢
      next u =>
        rw [off,show 1+(j-1)=j by omega] at t
        exact t

set_option maxHeartbeats 1600000 in
theorem single_desc {v : StreamR} (h : single i y v) : Desc (i+1) v := by
  intro j e
  have t := scan_desc h.2.2 j (by omega)
  rw [off,Nat.add_comm] at t
  split at t
  · next u => rwa [u] at t ⊢
  next u =>
    rw [off,show 1+(j-1)=j by omega] at t
    exact t

set_option maxHeartbeats 1600000 in
theorem triple_desc {v : StreamR} (h : triple i v) : Desc (i+3) v := by
  intro j e
  match j with
  | 0 => exact h.2.1
  | 1 => exact h.2.2.1
  | j+2 =>
    have t := scan_desc h.2.2.2 j (by omega)
    rw [off,Nat.add_comm] at t
    split at t
    · next u => rwa [u] at t ⊢
    next u =>
      rw [off,show 3+(j-1)=j+2 by omega] at t
      exact t

set_option maxHeartbeats 1600000 in
theorem descent (v : w ∈ words T.P r) (t : Desc r (logs T.N w)) :
    StrictAntiOn w ↑(range r) := by
  apply desc_from
  intro j e
  have h := (words_mem.mp v).1
  exact (log_inc T.sample.big (T.sound _ (h _ e)) (T.sound _ (h _ (by omega)))).mp (t j e)

set_option maxHeartbeats 1600000 in
theorem test_guard (v : w ∈ words T.P r) (t : Desc r (logs T.N w)) :
    inWindow T.N α (marks r w) ↔ guard r α (logs T.N w) := by
  have a := (descent v t).injOn
  rw [inWindow,exponent,marks,card_image_of_injOn a,card_range,sum_image a]
  rfl

end
end R124.Paper.Narrow.Placement
end
