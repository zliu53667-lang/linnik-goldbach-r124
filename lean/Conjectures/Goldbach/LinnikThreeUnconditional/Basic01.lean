import Conjectures.Goldbach.LinnikThreeUnconditional.Basis
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.ZMod.Units

-- R124.Finite
section
namespace R124

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def area : List (Nat × Nat) → Nat
  | [] => 0
  | (width, height) :: rest => width * height + area rest

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def widthSum : List (Nat × Nat) → Nat
  | [] => 0
  | (width, _) :: rest => width + widthSum rest

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def ordered : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | top, (width, height) :: rest =>
    decide (0 < width ∧ height ≤ top) && ordered height rest

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem ledger :
    bands.length = 150 ∧ widthSum bands = 11320 ∧
    ordered 26652908348 bands = true ∧ area bands = 196960748238200 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
inductive Dominates : List (Nat × Nat) → List Nat → Prop where
  | nil : Dominates [] []
  | step {w h x : Nat} {rs xs} :
      x ≤ w*h → Dominates rs xs → Dominates ((w,h)::rs) (x::xs)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem aggregate {rs xs} (h : Dominates rs xs) : xs.sum ≤ area rs := by
  induction h with
  | nil => exact Nat.le_refl _
  | step hx _ ih => exact Nat.add_le_add hx ih

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem margin :
    49 * (area bands + 1095000000000) + 51 * 934 * 2000000000 <
    49 * 200000000000000 := by
  rw [ledger.2.2.2]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem signedBound (m v₂ v₃ : Nat) (xs : List Nat)
    (main : 49*m + 51*934*2000000000 ≥ 49*200000000000000)
    (layers : Dominates bands xs)
    (signed : 49*m + v₂ ≤ 50*v₃ + 49*xs.sum) :
    1072000000000 < v₃ := by
  have h := aggregate layers
  have hm := margin
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
structure Row where
  p : Nat
  q : Nat
  i : Nat
  j : Nat
  k : Nat

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def Valid (N L : Nat) (r : Row) : Prop :=
  IsPrime r.p ∧ IsPrime r.q ∧ r.p ≠ r.q ∧
  1 ≤ r.i ∧ r.i < r.j ∧ r.j < r.k ∧ r.k ≤ L ∧
  N = r.p + r.q + 2 ^ r.i + 2 ^ r.j + 2 ^ r.k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def Represents (N L : Nat) : Prop := ∃ r : Row, Valid N L r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def mass (weight : Row → Nat) (rows : List Row) : Nat := (rows.map weight).sum

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem extract (N L : Nat) (weight : Row → Nat) (rows : List Row)
    (sound : ∀ r ∈ rows, 0 < weight r → Valid N L r)
    (pos : 0 < mass weight rows) : Represents N L := by
  induction rows with
  | nil => simp [mass] at pos
  | cons r rs ih =>
    by_cases h : 0 < weight r
    · exact ⟨r, sound r (by simp) h⟩
    · have hz : weight r = 0 := by omega
      apply ih (fun x hx => sound x (List.mem_cons_of_mem _ hx))
      simpa [mass, hz] using pos

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem finiteReduction (N L m v₂ v₃ loss : Nat) (xs : List Nat)
    (weight : Row → Nat) (rows : List Row)
    (main : 49*m + 51*934*2000000000 ≥ 49*200000000000000)
    (layers : Dominates bands xs)
    (signed : 49*m + v₂ ≤ 50*v₃ + 49*xs.sum)
    (small : loss ≤ 12000000000)
    (retain : v₃ ≤ mass weight rows + loss)
    (sound : ∀ r ∈ rows, 0 < weight r → Valid N L r) :
    1060000000000 < mass weight rows ∧ Represents N L := by
  have h := signedBound m v₂ v₃ xs main layers signed
  exact ⟨by omega, extract N L weight rows sound (by omega)⟩

end R124

namespace R124

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem extractionConstants :
    33^2 * 10^15 * 1000^2 > 2 * 10000^2 * 6 * 10 * (2500 * 3414)^2 ∧
    2 * 2 * 10^7 = 16 * 1000 * 2500 := by
  decide

end R124
end

-- R124.Moments
section
namespace R124

abbrev Sample := Nat × Nat
def first (xs : List Sample) := (xs.map Prod.snd).sum
def second (xs : List Sample) := (xs.map (fun x => x.2 * x.2)).sum
def tall (d : Nat) (x : Sample) : Bool := decide (d < 500*x.2)
def hits (d : Nat) (xs : List Sample) := ((xs.filter (tall d)).map Prod.fst)

private theorem twiceProd (x y : Nat) : x*y + x*y ≤ x*x + y*y := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm a x]
    omega
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm a y]
    omega

private theorem stepBig (y d : Nat) :
    400000000000*(d*y) ≤ y*y + 40000000000000000000000*(d*d) := by
  have h := twiceProd (200000000000*d) y
  rw [Nat.mul_assoc 200000000000 d y,
      Nat.mul_mul_mul_comm 200000000000 d 200000000000 d] at h
  omega

private theorem linearBound (xs : List Sample) (d : Nat) :
    400000000000*(d*first xs) ≤ second xs +
      800000000*(d*d*xs.length) + 40000000000000000000000*(d*d*(hits d xs).length) := by
  induction xs with
  | nil => simp [first,second,hits]
  | cons x xs ih =>
    have f : first (x::xs) = x.2 + first xs := by simp [first]
    have g : second (x::xs) = x.2*x.2 + second xs := by simp [second]
    rw [f,g,List.length_cons,Nat.mul_add d, Nat.mul_succ (d*d)]
    by_cases t : d < 500*x.2
    · have hh : hits d (x::xs) = x.1 :: hits d xs := by simp [hits,tall,t]
      rw [hh,List.length_cons,Nat.mul_succ (d*d)]
      have := stepBig x.2 d
      omega
    · have hh : hits d (x::xs) = hits d xs := by simp [hits,tall,t]
      rw [hh]
      have small := Nat.mul_le_mul_left d (Nat.le_of_not_gt t)
      rw [Nat.mul_left_comm d 500] at small
      omega

theorem manyHits (xs : List Sample) (d : Nat) (hd : 0 < d)
    (mean : 53*(d*xs.length) ≤ 10000*first xs)
    (moment : second xs ≤ 800000000*(d*d*xs.length)) :
    13*xs.length ≤ 10^15*(hits d xs).length := by
  have u := linearBound xs d
  have lo := Nat.mul_le_mul_left d mean
  rw [Nat.mul_left_comm d 53, Nat.mul_left_comm d 10000, ← Nat.mul_assoc d d] at lo
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hd hd)
  rw [Nat.mul_left_comm (d*d) 13, Nat.mul_left_comm (d*d) (10^15)]
  omega

end R124
end

-- R124.Extraction
section
namespace R124

theorem pack (xs : List Nat) (capacity : ∀ a, xs.count a ≤ 6) :
    ∃ hs : List Nat, hs.Nodup ∧ (∀ a ∈ hs, a ∈ xs) ∧ xs.length ≤ 6*hs.length := by
  match xs with
  | [] => exact ⟨[], by simp⟩
  | a::ys =>
    let zs := ys.filter (fun b => decide ¬(b == a) = true)
    have small : zs.length < (a::ys).length := by
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    have cap : ∀ b, zs.count b ≤ 6 := fun b =>
      Nat.le_trans (List.Sublist.count_le b (List.filter_sublist)) <|
        Nat.le_trans List.count_le_count_cons (capacity b)
    obtain ⟨hs,nd,sub,h⟩ := pack zs cap
    have len : ys.length = ys.count a + zs.length := by
      rw [List.count_eq_countP]
      unfold zs
      exact (List.length_eq_countP_add_countP (l:=ys) (fun b => b == a)).trans
        (by rw [List.countP_eq_length_filter (p:=fun b => decide ¬(b == a) = true)])
    refine ⟨a::hs, List.nodup_cons.mpr ⟨?_,nd⟩, ?_, ?_⟩
    · intro ha
      have z := sub _ ha
      simp [zs] at z
    · intro b hb
      rcases List.mem_cons.mp hb with eq|mem
      · simp [eq]
      · exact List.mem_cons_of_mem _ (List.mem_filter.mp (sub b mem)).1
    · have c := capacity a
      rw [List.count_cons_self] at c
      simp only [List.length_cons]
      omega
termination_by xs.length
decreasing_by exact small

def AtShift (N h : Nat) (pq : Nat × Nat) : Prop :=
  IsPrime pq.1 ∧ IsPrime pq.2 ∧ pq.1 ≠ pq.2 ∧ N = pq.1 + pq.2 + h

def Triple (L h : Nat) : Prop :=
  ∃ i j k : Nat, 1 ≤ i ∧ i < j ∧ j < k ∧ k ≤ L ∧ h = 2^i + 2^j + 2^k

def PairList (N h : Nat) (ps : List (Nat × Nat)) : Prop :=
  ps.Nodup ∧ ∀ pq ∈ ps, AtShift N h pq

def Supports (N L A B d : Nat) (x : Sample) : Prop :=
  0 < x.2 → Triple L x.1 ∧ ∃ ps, PairList N x.1 ps ∧
    A*x.2 ≤ 1250*(d*(B*ps.length))

def Rich (N L A B h : Nat) : Prop :=
  Triple L h ∧ ∃ ps, PairList N h ps ∧ A < 625000*(B*ps.length)

theorem richOfTall {N L A B d : Nat} {x : Sample}
    (ha : 0 < A) (above : tall d x = true) (sound : Supports N L A B d x) :
    Rich N L A B x.1 := by
  have t : d < 500*x.2 := of_decide_eq_true above
  obtain ⟨triple,ps,psok,hi⟩ := sound (by omega)
  refine ⟨triple,ps,psok,?_⟩
  have gt := Nat.mul_lt_mul_of_pos_left t ha
  rw [Nat.mul_left_comm A 500, Nat.mul_comm A d] at gt
  apply Nat.lt_of_mul_lt_mul_left (a:=d)
  rw [Nat.mul_left_comm d 625000]
  omega

theorem manyShifts {N L A B d : Nat} (xs : List Sample)
    (hd : 0 < d) (ha : 0 < A)
    (total : xs.length = L^3)
    (mean : 53*(d*xs.length) ≤ 10000*first xs)
    (moment : second xs ≤ 800000000*(d*d*xs.length))
    (sound : ∀ x ∈ xs, Supports N L A B d x)
    (capacity : ∀ h, (hits d xs).count h ≤ 6) :
    ∃ hs : List Nat, hs.Nodup ∧ 2*L^3 ≤ 10^15*hs.length ∧
      ∀ h ∈ hs, Rich N L A B h := by
  obtain ⟨hs,nd,sub,bound⟩ := pack _ capacity
  refine ⟨hs, nd, ?_, ?_⟩
  · have hh := manyHits xs d hd mean moment
    omega
  · intro h mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (sub h mem)
    obtain ⟨xin,t⟩ := List.mem_filter.mp hx
    exact richOfTall ha t (sound x xin)

theorem representsOfRich {N L A B h : Nat} (r : Rich N L A B h) : Represents N L := by
  obtain ⟨⟨i,j,k,hi,hij,hjk,hk,he⟩,ps,⟨_,valid⟩,num⟩ := r
  have pos : 0 < ps.length := by
    apply Nat.pos_of_ne_zero
    intro hz
    have eq : ps.length = 0 := by omega
    simp [eq] at num
  obtain ⟨⟨p,q⟩,hin⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨hp,hq,hpq,eq⟩ := valid _ hin
  refine ⟨⟨p,q,i,j,k⟩, hp,hq,hpq,hi,hij,hjk,hk,?_⟩
  simpa only [he, Nat.add_assoc] using eq

end R124
end

-- R124.Bridge
section
namespace R124

def unit : Nat := 200000000000000

inductive LayerCaps (z : Nat) : List (Nat × Nat) → List Nat → Prop where
  | nil : LayerCaps z [] []
  | step {w h x : Nat} {rs xs} :
      x ≤ (w*h)*z → LayerCaps z rs xs → LayerCaps z ((w,h)::rs) (x::xs)

theorem sumCaps {z rs xs} (h : LayerCaps z rs xs) : xs.sum ≤ area rs * z := by
  induction h with
  | nil => simp [area]
  | step hx _ ih =>
    rw [area,Nat.add_mul,List.sum_cons]
    exact Nat.add_le_add hx ih

theorem meanOfBudget {z m v₂ v₃ loss retained : Nat} {errors : List Nat}
    (main : 49*unit*z ≤ 49*m + (51*934*2000000000)*z)
    (caps : LayerCaps z bands errors)
    (signed : 49*m + v₂ ≤ 50*v₃ + 49*errors.sum)
    (small : loss ≤ 12000000000*z)
    (keep : v₃ ≤ retained + loss) :
    53*(unit*z) ≤ 10000*retained := by
  have e := sumCaps caps
  rw [ledger.2.2.2] at e
  unfold unit at *
  omega

structure Budget (N L A B : Nat) where
  precision : Nat
  positive : 0 < precision
  numPos : 0 < A
  denPos : 0 < B
  xs : List Sample
  total : xs.length = L^3
  m : Nat
  v₂ : Nat
  v₃ : Nat
  loss : Nat
  errors : List Nat
  main : 49*unit*(precision*xs.length) ≤ 49*m + (51*934*2000000000)*(precision*xs.length)
  caps : LayerCaps (precision*xs.length) bands errors
  signed : 49*m + v₂ ≤ 50*v₃ + 49*errors.sum
  small : loss ≤ 12000000000*(precision*xs.length)
  keep : v₃ ≤ first xs + loss
  moment : second xs ≤ 800000000*((unit*precision)*(unit*precision)*xs.length)
  sound : ∀ x ∈ xs, Supports N L A B (unit*precision) x
  capacity : ∀ h, (hits (unit*precision) xs).count h ≤ 6

theorem quantitative {N L A B : Nat} (b : Budget N L A B) :
    ∃ hs : List Nat, hs.Nodup ∧ 2*L^3 ≤ 10^15*hs.length ∧
      ∀ h ∈ hs, Rich N L A B h := by
  have hh := meanOfBudget b.main b.caps b.signed b.small b.keep
  rw [← Nat.mul_assoc unit b.precision b.xs.length] at hh
  exact manyShifts b.xs (Nat.mul_pos (by decide : 0 < unit) b.positive)
    b.numPos b.total hh b.moment b.sound b.capacity

theorem representation {N L A B : Nat} (b : Budget N L A B) (hL : 0 < L) :
    Represents N L := by
  obtain ⟨hs,_,n,good⟩ := quantitative b
  have pos : 0 < L^3 := Nat.pow_pos hL
  obtain ⟨h,ok⟩ := List.exists_mem_of_length_pos (by omega : 0 < hs.length)
  exact representsOfRich (good h ok)

def ThreePowersTarget : Prop :=
  ∃ N₀ : Nat, ∀ N ≥ N₀, N % 2 = 0 → ∃ L : Nat, Represents N L

theorem targetOfBudgets
    (hb : ∃ N₀ : Nat, ∀ N ≥ N₀, N % 2 = 0 →
        ∃ L A B : Nat, 0 < L ∧ Nonempty (Budget N L A B)) :
    ThreePowersTarget := by
  obtain ⟨N₀,provide⟩ := hb
  refine ⟨N₀, ?_⟩
  intro N ge even
  obtain ⟨L,A,B,hL,⟨b⟩⟩ := provide N ge even
  exact ⟨L,representation b hL⟩

end R124
end

-- R124Analysis.Triples
section
namespace R124.Paper
open Finset
abbrev Index := ℕ × ℕ × ℕ
abbrev Pair := ℕ × ℕ

def box (L : ℕ) : Finset ℕ := Icc 1 L
def square (L : ℕ) := box L ×ˢ box L
def cube (L : ℕ) := box L ×ˢ square L
def shift (t : Index) : ℕ := 2^t.1 + 2^t.2.1 + 2^t.2.2
def clean (t : Index) := t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
instance cleanDec (t : Index) : Decidable (clean t) := by unfold clean; infer_instance

@[simp] theorem card_box (L : ℕ) : #(box L) = L := by simp [box]
@[simp] theorem card_square (L : ℕ) : #(square L) = L^2 := by simp [square, pow_two]
@[simp] theorem card_cube (L : ℕ) : #(cube L) = L^3 := by
  rw [cube, card_product, card_box, card_square]; ring

theorem collisions (L : ℕ) : #{t ∈ cube L | ¬ clean t} ≤ 3 * L^2 := by
  let a := fun p : Pair => (p.1,p.1,p.2)
  let b := fun p : Pair => (p.1,p.2,p.1)
  let c := fun p : Pair => (p.1,p.2,p.2)
  let s := square L
  have sub : {t ∈ cube L | ¬ clean t} ⊆ (s.image a ∪ s.image b) ∪ s.image c := by
    rintro ⟨i,j,k⟩ ht
    obtain ⟨hm,h⟩ := mem_filter.mp ht
    obtain ⟨hi,hjk⟩ := mem_product.mp hm
    obtain ⟨hj,hk⟩ := mem_product.mp hjk
    change ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k) at h
    by_cases ij : i = j
    · subst j
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨(i,k),mem_product.mpr ⟨hi,hk⟩,rfl⟩))
    by_cases ik : i = k
    · subst k
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩))
    have jk : j = k := by omega
    subst k
    exact mem_union_right _ (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩)
  apply (card_le_card sub).trans
  refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) card_image_le).trans ?_)
  refine (Nat.add_le_add (Nat.add_le_add card_image_le card_image_le) le_rfl).trans ?_
  simp only [s, card_square]
  omega

def orders (a b c : ℕ) : Finset Index :=
  {(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)}

theorem orders_card (a b c : ℕ) : #(orders a b c) ≤ 6 := by
  unfold orders
  iterate 5 refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (card_singleton _).le

theorem ordered {L : ℕ} {t : Index} (hm : t ∈ cube L) (hc : clean t) :
    ∃ a b c, 1 ≤ a ∧ a < b ∧ b < c ∧ c ≤ L ∧ shift t = 2^a + 2^b + 2^c ∧
      t ∈ orders a b c := by
  rcases t with ⟨i,j,k⟩
  simp only [cube, square, box, mem_product, mem_Icc] at hm
  change i ≠ j ∧ i ≠ k ∧ j ≠ k at hc
  have w : (i < j ∧ j < k) ∨ (i < k ∧ k < j) ∨ (j < i ∧ i < k) ∨
      (j < k ∧ k < i) ∨ (k < i ∧ i < j) ∨ (k < j ∧ j < i) := by omega
  rcases w with h|h|h|h|h|h
  · exact ⟨i,j,k,by omega,h.1,h.2,by omega,rfl,by simp [orders]⟩
  · exact ⟨i,k,j,by omega,h.1,h.2,by omega,by simp [shift,add_right_comm],by simp [orders]⟩
  · exact ⟨j,i,k,by omega,h.1,h.2,by omega,by simp [shift,add_comm],by simp [orders]⟩
  · exact ⟨j,k,i,by omega,h.1,h.2,by omega,by simp [shift,add_comm,add_assoc],by simp [orders]⟩
  · exact ⟨k,i,j,by omega,h.1,h.2,by omega,by simp [shift,add_comm,add_left_comm,add_assoc],by simp [orders]⟩
  · exact ⟨k,j,i,by omega,h.1,h.2,by omega,by simp [shift,add_comm,add_assoc],by simp [orders]⟩

theorem shift_capacity {s : Finset Index} {L : ℕ}
    (hs : ∀ t ∈ s, t ∈ cube L ∧ clean t) (h : ℕ) :
    #{t ∈ s | shift t = h} ≤ 6 := by
  by_cases ex : ∃ t ∈ s, shift t = h
  · obtain ⟨t,ht,rfl⟩ := ex
    obtain ⟨a,b,c,_,ab,bc,_,he,_⟩ := ordered (hs t ht).1 (hs t ht).2
    refine le_trans (card_le_card ?_) (orders_card a b c)
    intro u hu
    obtain ⟨hu,eq⟩ := mem_filter.mp hu
    obtain ⟨i,j,k,_,ij,jk,_,he',hm⟩ := ordered (hs u hu).1 (hs u hu).2
    obtain ⟨rfl,rfl,rfl⟩ := shiftInjective ij jk ab bc (he'.symm.trans (eq.trans he))
    exact hm
  · have hz : {t ∈ s | shift t = h} = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact ex ⟨t,(mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
    simp [hz]

theorem pack_shifts {s : Finset Index} {L : ℕ}
    (hs : ∀ t ∈ s, t ∈ cube L ∧ clean t) : #s ≤ 6 * #(s.image shift) := by
  calc
    Finset.card s = ∑ h ∈ s.image shift, #{t ∈ s | shift t = h} := card_eq_sum_card_image shift s
    _ ≤ ∑ _h ∈ s.image shift, 6 := sum_le_sum (fun h _ => shift_capacity hs h)
    _ = _ := by simp [mul_comm]

theorem prime_iff (p : ℕ) : IsPrime p ↔ p.Prime := by
  exact Nat.prime_def.symm

end R124.Paper
end

-- R124Analysis.Scores
section
namespace R124.Paper
open Finset Filter Topology
noncomputable section

def cutoff (N : ℕ) : ℕ := ⌊Real.logb 2 ((N : ℝ) / (16 * Real.logb 2 N))⌋₊

theorem cutoff_tendsto : Tendsto cutoff atTop atTop := by
  have hh : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
    have lim := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have pos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (Real.log_pos hx) (by linarith)
    simpa only [Function.comp_def, id_eq, inv_div] using
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨lim,pos⟩))
  have hh' : Tendsto (fun n : ℕ => (n : ℝ) / (16 * Real.logb 2 n)) atTop atTop := by
    have d : 0 < Real.log 2 / 16 := by positivity
    refine (((hh.comp tendsto_natCast_atTop_atTop).atTop_mul_const d)).congr ?_
    intro n
    simp only [Function.comp_apply, Real.logb, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  exact tendsto_nat_floor_atTop.comp ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp hh')

theorem part_bound {α : Type*} (v : α → ℝ) {s t : Finset α} (sub : s ⊆ t) (r : ℝ) :
    2*r * ∑ x ∈ s, v x ≤ ∑ x ∈ t, v x ^ 2 + r^2 * s.card := by
  calc
    _ = ∑ x ∈ s, 2*r * v x := mul_sum _ _ _
    _ ≤ ∑ x ∈ s, (v x ^ 2 + r ^ 2) :=
      sum_le_sum (fun x _ => by nlinarith [sq_nonneg (v x - r)])
    _ = (∑ x ∈ s, v x ^ 2) + r ^ 2 * s.card := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm (s.card : ℝ)]
    _ ≤ _ := add_le_add_left (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => sq_nonneg (v x))) _

def selected (L : ℕ) (v : Index → ℝ) : Finset Index :=
  {t ∈ cube L | clean t ∧ (1:ℝ)/500 < v t}

theorem clean_loss {L : ℕ} (hl : 10^20 ≤ L) {v : Index → ℝ}
    (second : ∑ t ∈ cube L, v t ^ 2 ≤ 800000000 * (L:ℝ)^3) :
    ∑ t ∈ cube L with ¬ clean t, v t ≤ (L:ℝ)^3 / 100000 := by
  have h : (10:ℝ)^20 ≤ L := by exact_mod_cast hl
  have hh : (10:ℝ)^20 * (L:ℝ)^2 ≤ (L:ℝ)^3 := by
    convert mul_le_mul_of_nonneg_right h (sq_nonneg (L:ℝ)) using 1
    ring
  have cards : (#{t ∈ cube L | ¬clean t} : ℝ) ≤ 3*(L:ℝ)^2 := by exact_mod_cast collisions L
  have part := part_bound v (filter_subset (fun t => ¬ clean t) (cube L)) (10^14)
  linarith only [part, second, cards, hh, sq_nonneg (L:ℝ)]

theorem many_ordered {L : ℕ} (hl : 10^20 ≤ L) {v : Index → ℝ}
    (first : (520:ℝ)/100000 * (L:ℝ)^3 ≤ ∑ t ∈ cube L, v t)
    (second : ∑ t ∈ cube L, v t ^ 2 ≤ 800000000 * (L:ℝ)^3) :
    12 * L^3 ≤ 10^15 * #(selected L v) := by
  let s := {t ∈ cube L | clean t}
  have low : (519:ℝ)/100000 * (L:ℝ)^3 ≤ ∑ t ∈ s, v t := by
    have dec := sum_filter_add_sum_filter_not (cube L) clean v
    unfold s
    linarith only [first, clean_loss hl second, dec]
  have id : selected L v = s.filter (fun t => 1/500 < v t) := by
    simp only [s, selected, filter_filter]
  have small : ∑ t ∈ s with ¬ (1/500 < v t), v t ≤ (L:ℝ)^3 / 500 := by
    let u := s.filter (fun t => ¬ (1/500 < v t))
    have sub : u ⊆ cube L := (filter_subset _ _).trans (filter_subset _ _)
    have card : (u.card : ℝ) ≤ (L:ℝ)^3 := by
      exact_mod_cast (card_le_card sub).trans_eq (card_cube L)
    calc
      _ ≤ ∑ _t ∈ u, (1:ℝ)/500 := sum_le_sum (fun _ ht => le_of_not_gt (mem_filter.mp ht).2)
      _ = u.card / (500:ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by gcongr
  have dec := sum_filter_add_sum_filter_not s (fun t => 1/500 < v t) v
  rw [← id] at dec
  have part := part_bound v (filter_subset (fun t => clean t ∧ 1 / 500 < v t) (cube L)) (250000000000)
  change 2*(250000000000) * ∑ t ∈ selected L v, v t ≤
    ∑ t ∈ cube L, v t ^ 2 + (250000000000 : ℝ)^2 * (selected L v).card at part
  have goal : 12 * (L:ℝ)^3 ≤ 10^15 * ((selected L v).card : ℝ) := by
    linarith only [low, small, dec, part, second, show 0 ≤ (L:ℝ)^3 by positivity]
  exact_mod_cast goal

theorem many_distinct {L : ℕ} (hl : 10^20 ≤ L) {v : Index → ℝ}
    (first : (520:ℝ)/100000 * (L:ℝ)^3 ≤ ∑ t ∈ cube L, v t)
    (second : ∑ t ∈ cube L, v t ^ 2 ≤ 800000000 * (L:ℝ)^3) :
    2 * L^3 ≤ 10^15 * #((selected L v).image shift) := by
  have card := many_ordered hl first second
  have cap : #(selected L v) ≤ 6 * #((selected L v).image shift) := by
    apply pack_shifts (L := L)
    intro t ht
    obtain ⟨hm,hc,_⟩ := mem_filter.mp ht
    exact ⟨hm,hc⟩
  omega

end
end R124.Paper
end

-- R124Analysis.Deletion
section
namespace R124.Paper
open Finset Filter Topology
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def onLine (N h : ℕ) : Finset Pair := {a ∈ square N | a.1 + a.2 + h = N}
def genuine (a : Pair) := a.1.Prime ∧ a.2.Prime ∧ a.1 ≠ a.2
instance genuineDec (a : Pair) : Decidable (genuine a) := by unfold genuine; infer_instance
def primePairs (N h : ℕ) := (onLine N h).filter genuine

def wt (N : ℕ) (w : ℕ → ℝ) (ij : Pair) (a : Pair) : ℝ :=
  Λ a.1 * w (a.1+2^ij.1) * (Λ a.2 * w (a.2+2^ij.2)) / (2*N)

def ijOf (t : Index) : Pair := (t.1,t.2.1)

def raw (N : ℕ) (w : ℕ → ℝ) (t : Index) : ℝ :=
  ∑ a ∈ onLine N (shift t), wt N w (ijOf t) a

def score (N : ℕ) (w : ℕ → ℝ) (t : Index) : ℝ :=
  ∑ a ∈ primePairs N (shift t), wt N w (ijOf t) a

def ValidWeight (w : ℕ → ℝ) := ∀ x, 0 ≤ w x ∧ w x ≤ 50

theorem wt_nonneg {w : ℕ → ℝ} (hw : ValidWeight w) (N : ℕ) (ij a : Pair) :
    0 ≤ wt N w ij a := by
  have p (n i : ℕ) : 0 ≤ Λ n * w (n+2^i) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hw _).1
  exact div_nonneg (mul_nonneg (p _ _) (p _ _)) (by positivity)

def perPair (N : ℕ) := 1250 * Real.log N ^ 2 / N

theorem wt_le {N : ℕ} {w : ℕ → ℝ} (hw : ValidWeight w) (ij : Pair)
    {a : Pair} (ha : a ∈ square N) : wt N w ij a ≤ perPair N := by
  have elem (n i : ℕ) (hn : n ∈ box N) :
      0 ≤ Λ n * w (n+2^i) ∧ Λ n * w (n+2^i) ≤ Real.log N * 50 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    have h : Λ n ≤ Real.log N := ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hu))
    exact ⟨mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hw _).1,
      mul_le_mul h (hw _).2 (hw _).1 (ArithmeticFunction.vonMangoldt_nonneg.trans h)⟩
  have e := elem _ ij.1 (mem_product.mp ha).1
  have f := elem _ ij.2 (mem_product.mp ha).2
  have p := mul_le_mul e.2 f.2 f.1 (e.1.trans e.2)
  refine (div_le_div_of_nonneg_right p (by positivity : 0 ≤ 2 * (N:ℝ))).trans_eq ?_
  unfold perPair
  rw [div_mul_eq_div_div]
  ring

theorem score_bounds {w : ℕ → ℝ} (hw : ValidWeight w) (N : ℕ) (t : Index) :
    0 ≤ score N w t ∧ score N w t ≤ (primePairs N (shift t)).card * perPair N := by
  refine ⟨sum_nonneg (fun _ _ => wt_nonneg hw _ _ _), ?_⟩
  calc
    _ ≤ ∑ _a ∈ primePairs N (shift t), perPair N :=
      sum_le_sum (fun _ ha => wt_le hw _ (mem_filter.mp (mem_filter.mp ha).1).1)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

def highPowers (N : ℕ) : Finset ℕ :=
  ((box (Nat.sqrt N)) ×ˢ (box (Nat.log 2 N))).image (fun z => z.1 ^ z.2)

theorem mem_highPowers {n N : ℕ} (hn : n ≤ N) (pow : IsPrimePow n) (np : ¬n.Prime) :
    n ∈ highPowers N := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp pow
  have hk' : 2 ≤ k := by
    by_contra! h
    have : k = 1 := by omega
    simp [this,hp] at np
  have hp' : p ≤ Nat.sqrt N := by
    apply Nat.le_sqrt.mpr
    rw [← pow_two]
    exact (Nat.pow_le_pow_right hp.pos hk').trans hn
  have up : k ≤ Nat.log 2 N :=
    Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le k).trans hn)
  exact mem_image.mpr ⟨(p,k),mem_product.mpr
    ⟨mem_Icc.mpr ⟨hp.pos,hp'⟩,mem_Icc.mpr ⟨hk,up⟩⟩,rfl⟩

def badCover (N h : ℕ) : Finset Pair :=
  insert ((N-h)/2,(N-h)/2)
    (((highPowers N).image (fun p => (p,N-h-p))) ∪
     ((highPowers N).image (fun q => (N-h-q,q))))

theorem bad_card (N h : ℕ) :
    #(badCover N h) ≤ 2 * Nat.sqrt N * Nat.log 2 N + 1 := by
  have s : #(highPowers N) ≤ Nat.sqrt N * Nat.log 2 N := by
    exact card_image_le.trans_eq (by rw [card_product,card_box,card_box])
  unfold badCover
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans s)
    (card_image_le.trans s)).trans_eq ?_)
  ring

theorem mem_bad {N h : ℕ} {w : ℕ → ℝ} {ij a : Pair}
    (ha : a ∈ onLine N h) (no : ¬ genuine a) (nz : wt N w ij a ≠ 0) :
    a ∈ badCover N h := by
  obtain ⟨p,q⟩ := a
  obtain ⟨_,he⟩ := mem_filter.mp ha
  change p + q + h = N at he
  change ¬ (p.Prime ∧ q.Prime ∧ p ≠ q) at no
  by_cases d : p = q
  · exact mem_insert.mpr (Or.inl (Prod.ext (by dsimp; omega) (by dsimp; omega)))
  apply mem_insert_of_mem
  by_cases pp : p.Prime
  · have nq : ¬q.Prime := fun pq => no ⟨pp,pq,d⟩
    have hq : Λ q ≠ 0 := fun hz => nz (by simp [wt,hz])
    have high := mem_highPowers (by omega : q ≤ N)
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hq) nq
    exact mem_union_right _ (mem_image.mpr ⟨q,high,Prod.ext (by dsimp; omega) rfl⟩)
  · have hp : Λ p ≠ 0 := fun hz => nz (by simp [wt,hz])
    have high := mem_highPowers (by omega : p ≤ N)
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hp) pp
    exact mem_union_left _ (mem_image.mpr ⟨p,high,Prod.ext rfl (by dsimp; omega)⟩)

def deleteCost (N : ℕ) : ℝ :=
  (2 * (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) + 1) * perPair N

theorem raw_le_score {w : ℕ → ℝ} (hw : ValidWeight w) (N : ℕ) (t : Index) :
    raw N w t ≤ score N w t + deleteCost N := by
  let b := (onLine N (shift t)).filter (fun a => ¬ genuine a)
  let c := b.filter (fun a => wt N w (ijOf t) a ≠ 0)
  have sub : c ⊆ badCover N (shift t) := by
    intro a ha
    obtain ⟨hb,ne⟩ := mem_filter.mp ha
    exact mem_bad (mem_filter.mp hb).1 (mem_filter.mp hb).2 ne
  have card : (c.card : ℝ) ≤ 2 * (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) + 1 := by
    exact_mod_cast (card_le_card sub).trans (bad_card _ _)
  have rem : ∑ a ∈ b, wt N w (ijOf t) a ≤ deleteCost N := by
    calc
      _ = ∑ a ∈ c, wt N w (ijOf t) a := by
        symm
        apply sum_subset (filter_subset _ _)
        exact fun a h ha => Classical.byContradiction fun nz => ha (mem_filter.mpr ⟨h,nz⟩)
      _ ≤ ∑ _a ∈ c, perPair N := sum_le_sum (fun a ha => wt_le hw _
          (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right card (by unfold perPair; positivity)
  unfold raw
  rw [← sum_filter_add_sum_filter_not _ genuine]
  exact add_le_add le_rfl rem

end
end R124.Paper
end

-- R124Analysis.Extraction
section
namespace R124.Paper
open Finset Filter Topology
noncomputable section

theorem deleteCost_tendsto : Tendsto deleteCost atTop (𝓝 0) := by
  have r : Tendsto (fun n : ℕ => Real.log n ^ 3 / Real.sqrt n) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (3:ℕ) (show (0:ℝ) < 1/2 by norm_num)
      ).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, Real.rpow_natCast, Real.sqrt_eq_rpow] using h
  have s : Tendsto (fun n : ℕ => Real.log n ^ 2 / (n:ℝ)) atTop (𝓝 0) := by
    exact (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have lim : Tendsto (fun n : ℕ => (2500 / Real.log 2)*(Real.log n ^ 3 / Real.sqrt n)
      + 1250*(Real.log n ^ 2 / (n:ℝ))) atTop (𝓝 0) := by
    simpa using (r.const_mul (2500 / Real.log 2)).add (s.const_mul 1250)
  refine squeeze_zero' (Eventually.of_forall (fun n => ?_)) ?_ lim
  · unfold deleteCost perPair; positivity
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lg : 0 < Real.log 2 := by positivity
  have hs : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [pow_two]; exact_mod_cast Nat.sqrt_le n
  have hl : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    simpa [Real.logb] using Real.natLog_le_logb n 2
  have p : 0 < Real.sqrt n := Real.sqrt_pos.2 np
  calc
    _ ≤ (2 * Real.sqrt n * (Real.log n / Real.log 2) + 1) * perPair n := by
      unfold deleteCost
      apply mul_le_mul_of_nonneg_right _ (by unfold perPair; positivity)
      gcongr
    _ = _ := by
      unfold perPair
      field_simp
      have eq := Real.sq_sqrt np.le
      ring_nf
      rw [eq]
      ring

def avg3 (L : ℕ) (v : Index → ℝ) := (∑ t ∈ cube L, v t) / (L:ℝ)^3

theorem raw_average {w : ℕ → ℝ} (hw : ValidWeight w) {N L : ℕ} (hl : 0 < L) :
    avg3 L (raw N w) ≤ avg3 L (score N w) + deleteCost N := by
  have h := sum_le_sum (s := cube L) (fun t _ => raw_le_score hw N t)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_cube, Nat.cast_pow] at h
  unfold avg3
  rw [div_le_iff₀ (by positivity : 0 < (L:ℝ)^3), add_mul,
    div_mul_cancel₀ _ (by positivity : (L:ℝ)^3 ≠ 0), mul_comm (deleteCost N)]
  exact h

def Quantitative (N L : ℕ) : Prop :=
  ∃ H : Finset ℕ, 2*L^3 ≤ 10^15 * H.card ∧ ∀ h ∈ H,
    Triple L h ∧ (N:ℝ) / (625000 * Real.log N ^ 2) < (primePairs N h).card

theorem quantitative_of_raw {N L : ℕ} {w : ℕ → ℝ} (hw : ValidWeight w)
    (hn : 2 ≤ N) (hl : 10^20 ≤ L) (cost : deleteCost N ≤ 1/100000)
    (first : (521:ℝ)/100000 ≤ avg3 L (raw N w))
    (second : avg3 L (fun t => score N w t ^ 2) ≤ 800000000) :
    Quantitative N L := by
  have lp : 0 < L := by omega
  have lp' : (0:ℝ) < (L:ℝ)^3 := by positivity
  have mean : (520:ℝ) / 100000 ≤ avg3 L (score N w) := by
    linarith only [first,cost,raw_average hw (N:=N) lp]
  have count := many_distinct hl (v := score N w)
    ((le_div_iff₀ lp').mp mean) ((div_le_iff₀ lp').mp second)
  refine ⟨_,count,?_⟩
  intro h hh
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hh
  obtain ⟨hm,hc,hi⟩ := mem_filter.mp ht
  obtain ⟨i,j,k,lo,ij,jk,up,eq,_⟩ := ordered hm hc
  refine ⟨⟨i,j,k,lo,ij,jk,up,eq⟩,?_⟩
  have n : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have log := Real.log_pos n
  have h := hi.trans_le (score_bounds hw N t).2
  unfold perPair at h
  rw [← mul_div_assoc, lt_div_iff₀ (by linarith : (0:ℝ) < N)] at h
  rw [div_lt_iff₀ (by positivity : 0 < 625000 * Real.log N ^ 2)]
  linarith only [h]

theorem represents_of_quantitative {N L : ℕ} (hl : 0 < L) (hq : Quantitative N L) :
    Represents N L := by
  obtain ⟨H,hh,prop⟩ := hq
  have l : 0 < L^3 := by positivity
  obtain ⟨h,hm⟩ := card_pos.mp (by omega : 0 < H.card)
  obtain ⟨⟨i,j,k,lo,ij,jk,up,eq⟩,num⟩ := prop h hm
  have cp : 0 < (primePairs N h).card := by
    have z := lt_of_le_of_lt (by positivity : 0 ≤ (N:ℝ) / (625000 * Real.log N ^ 2)) num
    exact_mod_cast z
  obtain ⟨⟨p,q⟩,mem⟩ := card_pos.mp cp
  obtain ⟨hh,hp,hq,ne⟩ := mem_filter.mp mem
  have e := (mem_filter.mp hh).2
  refine ⟨⟨p,q,i,j,k⟩, (prime_iff _).2 hp, (prime_iff _).2 hq, ne, lo, ij, jk, up, ?_⟩
  change p+q+h = N at e
  dsimp
  rw [eq] at e
  omega

end
end R124.Paper
end

-- R124Analysis.Layers
section
namespace R124.Paper
open MeasureTheory Filter Topology
noncomputable section

def circle : Measure ℝ := volume.restrict (Set.Ioc 0 1)
theorem on_circle {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) : Integrable f circle :=
  (hf.integrableOn_Icc (μ:=volume) (a:=0) (b:=1)).mono_set Set.Ioc_subset_Icc_self

def tailMass (f q : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ x, (if a < q x then f x else 0) ∂circle

def excess (f q : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ x, f x * max (q x - a) 0 ∂circle

theorem tail_integrable {f q : ℝ → ℝ} (hf : Continuous f) (hq : Continuous q) (a : ℝ) :
    Integrable (fun x => if a < q x then f x else 0) circle := by
  exact (on_circle hf).indicator (isOpen_lt (continuous_const (y:=a)) hq).measurableSet

theorem excess_step {f q : ℝ → ℝ} (hf : Continuous f) (hq : Continuous q)
    (h0 : ∀ x, 0 ≤ f x) (a b : ℝ) :
    excess f q a ≤ (b-a) * tailMass f q a + excess f q b := by
  unfold excess tailMass
  rw [← integral_const_mul, ← integral_add
    ((tail_integrable hf hq a).const_mul _) (on_circle (by fun_prop))]
  refine integral_mono (on_circle (by fun_prop))
    (((tail_integrable hf hq a).const_mul _).add (on_circle (by fun_prop))) ?_
  intro x
  dsimp only
  by_cases h : a < q x
  · rw [ite_eq_left h, max_eq_left (sub_nonneg.mpr h.le)]
    have aux := mul_le_mul_of_nonneg_left (le_max_left (q x - b) 0) (h0 x)
    linarith
  · rw [ite_eq_right h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
    simpa using mul_nonneg (h0 x) (le_max_right (q x - b) 0)

theorem excess_last {f q : ℝ → ℝ} (hf : Continuous f) (hq : Continuous q)
    (h0 : ∀ x, 0 ≤ f x) (hq2 : ∀ x, q x ≤ 2) {a : ℝ} (ha : 0 ≤ a) :
    excess f q a ≤ 2 * tailMass f q a := by
  unfold excess tailMass
  rw [← integral_const_mul]
  refine integral_mono (on_circle (by fun_prop)) ((tail_integrable hf hq a).const_mul _) ?_
  intro x
  dsimp only
  by_cases h : a < q x
  · rw [ite_eq_left h, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (max_le (by linarith [hq2 x]) (by norm_num)) (h0 x)
  · rw [ite_eq_right h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), mul_zero, mul_zero]

def EvenLarge : Filter ℕ := atTop ⊓ 𝓟 {n : ℕ | n % 2 = 0}

def Upper (u : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in EvenLarge, u n ≤ c + ε

def RowBounds (u : ℕ → ℝ → ℝ) : ℕ → List (ℕ × ℕ) → Prop
  | a, [] => Upper (fun n => u n (a / (20000:ℝ))) 0
  | a, (w,h)::rs => Upper (fun n => u n (a / (20000:ℝ))) (h / (10:ℝ)^10) ∧
      RowBounds u (a+w) rs

theorem layers {f q : ℕ → ℝ → ℝ} (hf : ∀ n, Continuous (f n))
    (hq : ∀ n, Continuous (q n)) (h0 : ∀ n x, 0 ≤ f n x) (hq2 : ∀ n x, q n x ≤ 2)
    {a : ℕ} {rs : List (ℕ × ℕ)}
    (bounds : RowBounds (fun n => tailMass (f n) (q n)) a rs) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in EvenLarge, excess (f n) (q n) (a / (20000:ℝ)) ≤
      (area rs:ℝ) / 200000000000000 + ((widthSum rs:ℝ)/20000 + 2)*ε := by
  induction rs generalizing a with
  | nil =>
    rw [RowBounds] at bounds
    filter_upwards [bounds ε he] with n h
    have term := excess_last (hf n) (hq n) (h0 n) (hq2 n)
      (show 0 ≤ a / (20000:ℝ) by positivity)
    simp only [area, widthSum, Nat.cast_zero]
    linarith only [term,h]
  | cons p rs ih =>
    obtain ⟨w,h⟩ := p
    rw [RowBounds] at bounds
    filter_upwards [bounds.1 ε he, ih bounds.2] with n hh hr
    have step := excess_step (hf n) (hq n) (h0 n)
      (a / 20000) ((a+w:ℕ) / 20000)
    have top := mul_le_mul_of_nonneg_left hh (show 0 ≤ (w:ℝ)/20000 by positivity)
    simp only [area,widthSum,Nat.cast_add,Nat.cast_mul] at *
    linarith only [step,top,hr]

theorem layer_integral {f q : ℕ → ℝ → ℝ}
    (hf : ∀ n, Continuous (f n)) (hq : ∀ n, Continuous (q n))
    (h0 : ∀ n x, 0 ≤ f n x) (h1 : ∀ n x, 0 ≤ q n x) (h2 : ∀ n x, q n x ≤ 2)
    (bounds : RowBounds (fun n => tailMass (f n) (q n)) 0 bands) :
    Upper (fun n => ∫ x, f n x * q n x ∂circle) (196960748238200/200000000000000) := by
  intro ε he
  filter_upwards [layers hf hq h0 h2 bounds (show 0 < ε/3 by positivity)] with n h
  rw [ledger.2.2.2,ledger.2.1] at h
  have eq : excess (f n) (q n) (0 / (20000:ℝ)) = ∫ x, f n x * q n x ∂circle := by
    simp [excess, max_eq_left (h1 n _)]
  rw [Nat.cast_zero,eq] at h
  norm_num at h
  linarith

end
end R124.Paper
end

-- R124Analysis.Fourier
section
namespace R124.Paper
open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def osc (k : ℤ) (x : ℝ) : ℂ := Complex.exp (k * (2 * Real.pi * Complex.I) * x)

theorem osc_cont (k : ℤ) : Continuous (osc k) := by unfold osc; fun_prop

@[simp] theorem osc_norm (k : ℤ) (x : ℝ) : ‖osc k x‖ = 1 := by
  simp [osc, Complex.norm_exp]

theorem osc_add (k j : ℤ) (x : ℝ) : osc (k+j) x = osc k x * osc j x := by
  simp [osc, add_mul, Complex.exp_add]

@[simp] theorem osc_zero (x : ℝ) : osc 0 x = 1 := by simp [osc]

theorem ortho (k : ℤ) :
    (∫ x, osc k x ∂circle) = if k = 0 then (1:ℂ) else 0 := by
  unfold circle
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  by_cases h : k = 0
  · simp [h]
  have hne : (k : ℂ) * (2 * Real.pi * Complex.I) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast h) (mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  unfold osc
  rw [integral_exp_mul_complex hne]
  simp [h, Complex.exp_int_mul_two_pi_mul_I]

def T (N L : ℕ) (w b : ℕ → ℝ) (x : ℝ) : ℂ :=
  (∑ i ∈ box L, ∑ n ∈ box N,
    ((b n * w (n+2^i) : ℝ) : ℂ) * osc (↑(n + 2^i : ℕ)) x) / L

def z (L : ℕ) (x : ℝ) : ℂ := (∑ k ∈ box L, osc (↑(2^k:ℕ)) x) / L
def Q (L : ℕ) (x : ℝ) : ℂ := (50 * z L x - 1) / 49

theorem T_cont (N L : ℕ) (w b : ℕ → ℝ) : Continuous (T N L w b) := by
  unfold T; have r124Fact0 := @osc_cont; fun_prop
theorem z_cont (L : ℕ) : Continuous (z L) := by unfold z; have r124Fact0 := @osc_cont; fun_prop
theorem Q_cont (L : ℕ) : Continuous (Q L) := by unfold Q; have r124Fact0 := @z_cont; fun_prop

theorem z_le (L : ℕ) (x : ℝ) : ‖z L x‖ ≤ 1 := by
  by_cases hl : L = 0
  · simp [z, hl]
  rw [z, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : 0 < (L:ℝ))]
  refine (norm_sum_le _ _).trans ?_
  simp

theorem Q_le (L : ℕ) (x : ℝ) : ‖Q L x‖ ≤ 51/49 := by
  rw [Q, norm_div]
  have h := norm_sub_le (50 * z L x) 1
  rw [norm_mul, norm_one] at h
  norm_num at h ⊢
  linarith [z_le L x]

def h2 (ij : Pair) : ℕ := 2^ij.1 + 2^ij.2

def pairWt (N : ℕ) (w b : ℕ → ℝ) (ij a : Pair) : ℝ :=
  b a.1 * w (a.1 + 2^ij.1) * (b a.2 * w (a.2 + 2^ij.2)) / (2*N)

def pairSum (N : ℕ) (w b : ℕ → ℝ) (ij : Pair) (r : ℕ) : ℝ :=
  ∑ a ∈ onLine N (h2 ij + r), pairWt N w b ij a

def freq (N r : ℕ) (ij a : Pair) : ℤ :=
  ((a.1 + a.2 + (h2 ij + r) : ℕ) : ℤ) - N

def slice (N L : ℕ) (w b : ℕ → ℝ) (r : ℕ) (x : ℝ) : ℂ :=
  T N L w b x ^ 2 * osc (r:ℤ) x * osc (-(N:ℤ)) x / (2*N)

theorem slice_cont (N L : ℕ) (w b : ℕ → ℝ) (r : ℕ) :
    Continuous (slice N L w b r) := by unfold slice; have r124Fact0 := @T_cont; have r124Fact1 := @osc_cont; fun_prop

theorem slice_expand (N L : ℕ) (w b : ℕ → ℝ) (r : ℕ) (x : ℝ) :
    slice N L w b r x =
    (∑ ij ∈ square L, ∑ a ∈ square N, (pairWt N w b ij a:ℂ) * osc (freq N r ij a) x) /
      (L:ℂ)^2 := by
  unfold slice T
  rw [div_pow, sq (∑ i ∈ box L, _)]
  simp only [square,sum_product,sum_mul_sum]
  simp only [sum_mul, sum_div]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ =>
    sum_congr rfl (fun p _ => sum_congr rfl (fun q _ => ?_))))
  have id : freq N r (i,j) (p,q) =
      ((p + 2^i : ℕ):ℤ) + ((q + 2^j : ℕ):ℤ) + r + -(N:ℤ) := by
    dsimp [freq,h2]; omega
  rw [id, osc_add, osc_add, osc_add]
  simp only [pairWt, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, Complex.ofReal_inv, div_eq_mul_inv]
  ring

theorem slice_integral (N L : ℕ) (w b : ℕ → ℝ) (r : ℕ) :
    (∫ x, slice N L w b r x ∂circle) =
      (((∑ ij ∈ square L, pairSum N w b ij r) / (L:ℝ)^2 : ℝ):ℂ) := by
  simp_rw [slice_expand]
  rw [integral_div, integral_finsetSum _ (fun _ _ => on_circle (by have r124Fact0 := @osc_cont; fun_prop)),
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl (fun ij _ => ?_)
  rw [integral_finsetSum _ (fun _ _ => on_circle (by have r124Fact0 := @osc_cont; fun_prop)), pairSum, onLine,
    sum_filter, Complex.ofReal_sum]
  refine sum_congr rfl (fun a _ => ?_)
  rw [integral_const_mul,ortho]
  have h : freq N r ij a = 0 ↔ a.1 + a.2 + (h2 ij + r) = N := by unfold freq; omega
  by_cases e : a.1 + a.2 + (h2 ij + r) = N <;> simp [h,e]

end
end R124.Paper
end

-- R124Analysis.Signed
section
namespace R124.Paper
open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def V₂ (N L : ℕ) (w b : ℕ → ℝ) : ℝ :=
  (∑ ij ∈ square L, pairSum N w b ij 0) / (L:ℝ)^2

def V₃ (N L : ℕ) (w b : ℕ → ℝ) : ℝ :=
  avg3 L (fun t => pairSum N w b (ijOf t) (2^t.2.2))

def signed (N L : ℕ) (w b : ℕ → ℝ) : ℝ :=
  (50 * V₃ N L w b - V₂ N L w b) / 49

theorem real_raw (N L : ℕ) (w : ℕ → ℝ) :
    V₃ N L w (fun n => Λ n) = avg3 L (raw N w) := rfl

theorem v2_nonneg (N L : ℕ) {w : ℕ → ℝ} (hw : ValidWeight w) :
    0 ≤ V₂ N L w (fun n => Λ n) := by
  exact div_nonneg (sum_nonneg (fun ij _ => sum_nonneg (fun a _ => wt_nonneg hw N ij a)))
    (sq_nonneg _)

def cubic (N L : ℕ) (w b : ℕ → ℝ) (x : ℝ) : ℂ :=
  T N L w b x ^ 2 * z L x * osc (-(N:ℤ)) x / (2*N)

def kernel (N L : ℕ) (w b : ℕ → ℝ) (x : ℝ) : ℂ :=
  T N L w b x ^ 2 * Q L x * osc (-(N:ℤ)) x / (2*N)

def density (N L : ℕ) (w b : ℕ → ℝ) (x : ℝ) : ℝ :=
  ‖T N L w b x‖ ^ 2 / (2*N)

theorem cubic_cont (N L : ℕ) (w b : ℕ → ℝ) :
    Continuous (cubic N L w b) := by unfold cubic; have r124Fact0 := @T_cont; have r124Fact1 := @z_cont; have r124Fact2 := @osc_cont; fun_prop
theorem kernel_cont (N L : ℕ) (w b : ℕ → ℝ) :
    Continuous (kernel N L w b) := by unfold kernel; have r124Fact0 := @T_cont; have r124Fact1 := @Q_cont; have r124Fact2 := @osc_cont; fun_prop
theorem density_cont (N L : ℕ) (w b : ℕ → ℝ) :
    Continuous (density N L w b) := by unfold density; have r124Fact0 := @T_cont; fun_prop

theorem cubic_expand (N L : ℕ) (w b : ℕ → ℝ) (x : ℝ) :
    cubic N L w b x = (∑ k ∈ box L, slice N L w b (2^k) x) / L := by
  simp only [cubic,z,slice,← sum_div,← sum_mul,← mul_sum]
  ring

theorem reindex (N L : ℕ) (w b : ℕ → ℝ) :
    (∑ k ∈ box L, ∑ ij ∈ square L, pairSum N w b ij (2^k)) =
    ∑ t ∈ cube L, pairSum N w b (ijOf t) (2^t.2.2) := by
  rw [sum_comm]
  simp only [cube,square,sum_product,ijOf]

theorem cubic_integral (N L : ℕ) (w b : ℕ → ℝ) :
    (∫ x, cubic N L w b x ∂circle) = (V₃ N L w b:ℂ) := by
  simp_rw [cubic_expand]
  rw [integral_div, integral_finsetSum _ (fun _ _ => on_circle (by have r124Fact0 := @slice_cont; fun_prop))]
  simp_rw [slice_integral]
  rw [← Complex.ofReal_sum, ← sum_div, reindex]
  unfold V₃ avg3
  rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow,
      Complex.ofReal_natCast, div_div, ← pow_succ]

theorem signed_integral (N L : ℕ) (w b : ℕ → ℝ) :
    (∫ x, kernel N L w b x ∂circle) = (signed N L w b:ℂ) := by
  have id (x : ℝ) :
      kernel N L w b x = (50 * cubic N L w b x - slice N L w b 0 x)/49 := by
    simp only [kernel,cubic,slice,Q,Nat.cast_zero,osc_zero]
    ring
  simp_rw [id]
  rw [integral_div, integral_sub (on_circle (by have c := @cubic_cont; fun_prop)) (on_circle (by have c := @slice_cont; fun_prop)),
      integral_const_mul, cubic_integral, slice_integral]
  simp only [signed,V₂,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat]

theorem kernel_norm (N L : ℕ) (w b : ℕ → ℝ) (x : ℝ) :
    ‖kernel N L w b x‖ = density N L w b x * ‖Q L x‖ := by
  simp only [kernel, density, norm_div, norm_mul, norm_pow, osc_norm,
    Complex.norm_natCast, mul_one]
  norm_num
  ring

theorem signed_abs (N L : ℕ) (w b : ℕ → ℝ) :
    |signed N L w b| ≤ ∫ x, density N L w b x * ‖Q L x‖ ∂circle := by
  have h := norm_integral_le_integral_norm (μ:=circle) (kernel N L w b)
  simpa only [signed_integral,kernel_norm, Complex.norm_real, Real.norm_eq_abs] using h

end
end R124.Paper
end

-- R124Analysis.Assembly
section
namespace R124.Paper
open Finset Filter Topology MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def mang (n : ℕ) : ℝ := Λ n

def ram (d n : ℕ) : ℝ :=
  ∑ u ∈ (Nat.gcd d n).divisors, (u:ℝ) * (ArithmeticFunction.moebius (d/u) : ℤ)

def radius (N : ℕ) : ℕ := ⌊(N:ℝ) ^ ((49999:ℝ)/100000)⌋₊

def truncation (N n : ℕ) : ℝ :=
  ∑ d ∈ box (radius N), (ArithmeticFunction.moebius d : ℤ) / (Nat.totient d:ℝ) * ram d n

def residual (N n : ℕ) : ℝ := mang n - truncation N n

def U (w : ℕ → ℝ) (N : ℕ) (a : ℝ) : ℝ :=
  tailMass (density N (cutoff N) w (residual N)) (fun x => ‖Q (cutoff N) x‖) a

def M₂ (w : ℕ → ℝ) (N : ℕ) :=
  V₂ N (cutoff N) w mang - V₂ N (cutoff N) w (residual N)
def M₃ (w : ℕ → ℝ) (N : ℕ) :=
  V₃ N (cutoff N) w mang - V₃ N (cutoff N) w (residual N)

def sPlus (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors with 2 < p, ((p:ℝ) - 1) / ((p:ℝ) - 2)
def side (N : ℕ) (t : Index) := sPlus (N - shift t)

theorem side_nonneg (N : ℕ) (t : Index) : 0 ≤ side N t := by
  unfold side sPlus
  refine prod_nonneg fun p hp => ?_
  have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  exact div_nonneg (by linarith) (by linarith)

def sieveScore (N : ℕ) (t : Index) : ℝ :=
  (primePairs N (shift t)).card * (Real.log N ^ 2 / (2 * N))

def PairUpper : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ N in EvenLarge, ∀ t ∈ cube (cutoff N),
    sieveScore N t ≤ (3.414+ε) * side N t + ε

def SideMoment : Prop :=
  Upper (fun N => avg3 (cutoff N) (fun t => side N t ^ 2)) 10

theorem score_square {w : ℕ → ℝ} (hw : ValidWeight w) (N : ℕ) (t : Index)
    (p : sieveScore N t ≤ (3.414+0.01) * side N t + 0.01) :
    score N w t ^ 2 ≤ 2500^2 * (3.45^2 * side N t ^ 2 + 0.05) := by
  obtain ⟨lo,hi⟩ := score_bounds hw N t
  have a : score N w t ≤ 2500 * ((3.414+0.01)*side N t + 0.01) := by
    refine hi.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ) ≤ 2500)))
    unfold perPair sieveScore
    rw [div_mul_eq_div_div]
    ring
  calc
    _ ≤ (2500 * ((3.414 + 0.01) * side N t + 0.01))^2 := by gcongr
    _ ≤ _ := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      nlinarith [sq_nonneg (side N t - 1/5), side_nonneg N t]

theorem positive_cutoff : ∀ᶠ N in EvenLarge, 10^20 ≤ cutoff N :=
  (cutoff_tendsto.eventually_ge_atTop _).filter_mono inf_le_left

theorem real_second {w : ℕ → ℝ} (hw : ValidWeight w) (p : PairUpper) (s : SideMoment) :
    ∀ᶠ N in EvenLarge, avg3 (cutoff N) (fun t => score N w t ^ 2) ≤ 800000000 := by
  filter_upwards [p 0.01 (by norm_num),s 0.01 (by norm_num),positive_cutoff] with N hp hs hl
  have lp : 0 < cutoff N := by omega
  have lp' : (0:ℝ) < (cutoff N:ℝ)^3 := by positivity
  unfold avg3 at *
  rw [div_le_iff₀ lp'] at hs ⊢
  have bound := sum_le_sum (s:= cube (cutoff N)) (fun t ht => score_square hw N t (hp t ht))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_cube,
    Nat.cast_pow] at bound
  linarith only [bound,hs,lp']

theorem residual_abs {w : ℕ → ℝ} (rows : RowBounds (U w) 0 bands) :
    Upper (fun N => |signed N (cutoff N) w (residual N)|)
      (196960748238200/200000000000000) := by
  have mass := layer_integral (fun N => density_cont N (cutoff N) w (residual N))
    (fun N => (Q_cont (cutoff N)).norm) (fun _ _ => by unfold density; positivity)
    (fun _ _ => norm_nonneg _) (fun N x => (Q_le (cutoff N) x).trans (by norm_num)) rows
  intro ε he
  filter_upwards [mass ε he] with N h
  exact (signed_abs N (cutoff N) w (residual N)).trans h

theorem signed_lower {w : ℕ → ℝ}
    (m₂ : Upper (M₂ w) (1 + 0.00934))
    (m₃ : Upper (fun N => -M₃ w N) (-(1 - 0.00934)))
    (rows : RowBounds (U w) 0 bands) :
    ∀ᶠ N in EvenLarge, (547:ℝ)/100000 ≤ signed N (cutoff N) w mang := by
  filter_upwards [m₂ 0.000001 (by norm_num), m₃ 0.000001 (by norm_num),
    residual_abs rows 0.000001 (by norm_num)] with N h₂ h₃ ha
  have a := (abs_le.mp ha).1
  unfold M₂ at h₂
  unfold M₃ at h₃
  unfold signed at a
  unfold signed
  linarith only [h₂,h₃,a]

theorem real_first {w : ℕ → ℝ} (hw : ValidWeight w)
    (m₂ : Upper (M₂ w) (1 + 0.00934))
    (m₃ : Upper (fun N => -M₃ w N) (-(1 - 0.00934)))
    (rows : RowBounds (U w) 0 bands) :
    ∀ᶠ N in EvenLarge, (521:ℝ)/100000 ≤ avg3 (cutoff N) (raw N w) := by
  filter_upwards [signed_lower m₂ m₃ rows] with N h
  have v : 0 ≤ V₂ N (cutoff N) w mang := v2_nonneg N (cutoff N) hw
  change (521:ℝ)/100000 ≤ V₃ N (cutoff N) w mang
  unfold signed at h
  linarith only [h,v]

structure Estimates (w : ℕ → ℝ) : Prop where
  weight : ValidWeight w
  upperTwo : Upper (M₂ w) (1+0.00934)
  lowerThree : Upper (fun N => -M₃ w N) (-(1-0.00934))
  levels : RowBounds (U w) 0 bands
  pairs : PairUpper
  sideMoment : SideMoment

def Claim : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, N % 2 = 0 → Quantitative N (cutoff N)

theorem claim_of_estimates {w : ℕ → ℝ} (h : Estimates w) : Claim := by
  have hcost : ∀ᶠ N in EvenLarge, deleteCost N ≤ 1/100000 :=
    (deleteCost_tendsto.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100000))).filter_mono
      inf_le_left
  have n : ∀ᶠ N in EvenLarge, 2 ≤ N := (eventually_ge_atTop 2).filter_mono inf_le_left
  have e : ∀ᶠ N in EvenLarge, Quantitative N (cutoff N) := by
    filter_upwards [n, positive_cutoff,hcost,
      real_first h.weight h.upperTwo h.lowerThree h.levels,
      real_second h.weight h.pairs h.sideMoment] with N hn hl hc h1 h2
    exact quantitative_of_raw h.weight hn hl hc h1 h2
  exact eventually_atTop.1 (eventually_inf_principal.1 e)

theorem target_of_claim (h : Claim) : ThreePowersTarget := by
  obtain ⟨n₀,hn⟩ := h
  obtain ⟨n₁,hl⟩ := eventually_atTop.mp (cutoff_tendsto.eventually_ge_atTop 1)
  refine ⟨max n₀ n₁,fun N ge even => ⟨cutoff N,?_⟩⟩
  exact represents_of_quantitative (hl N (le_of_max_le_right ge))
    (hn N (le_of_max_le_left ge) even)

theorem target_of_estimates {w : ℕ → ℝ} (h : Estimates w) : ThreePowersTarget :=
  target_of_claim (claim_of_estimates h)

end
end R124.Paper
end

-- R124Analysis.Endpoint
section
namespace R124.Paper
open Finset Filter Topology
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

theorem log_bound :
    ∀ᶠ n : ℕ in atTop, Real.log n ≤ 4 * (cutoff n : ℝ) := by
  have pos : 0 < Real.log 2 / 16 := by positivity
  have sm := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have small := (sm.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (ge_mem_nhds pos)
  filter_upwards [eventually_ge_atTop 2,cutoff_tendsto.eventually_ge_atTop 1,small]
    with n hn hl hs
  have nn : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have p : (0:ℝ) < n := by linarith
  have l : 0 < Real.log n := Real.log_pos nn
  have lg : 0 < Real.log 2 := by positivity
  have hq : 0 < Real.sqrt n := Real.sqrt_pos.2 p
  change Real.log n / ((n:ℝ) ^ ((1:ℝ)/2)) ≤ _ at hs
  rw [← Real.sqrt_eq_rpow, div_le_div_iff₀ hq (by norm_num : (0:ℝ)<16)] at hs
  have comp : Real.sqrt n ≤ (n:ℝ) / (16 * Real.logb 2 n) := by
    rw [Real.logb,le_div_iff₀ (by positivity), ← mul_div_assoc, ← mul_div_assoc,
      div_le_iff₀ lg]
    have eq := Real.sq_sqrt p.le
    nlinarith [mul_le_mul_of_nonneg_left hs hq.le, congrArg (fun r => r * Real.log 2) eq]
  have b := (Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hq comp).trans
    (Nat.lt_floor_add_one _).le
  change Real.logb 2 (Real.sqrt n) ≤ (cutoff n:ℝ)+1 at b
  rw [Real.logb,Real.log_sqrt p.le,div_le_iff₀ lg] at b
  have lb : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl' : (1:ℝ) ≤ cutoff n := by exact_mod_cast hl
  nlinarith

theorem sum_push {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → ℝ} {g : β → ℝ} (u : α → β)
    (map : ∀ x ∈ s, u x ∈ t) (inj : ∀ x ∈ s, ∀ y ∈ s, u x = u y → x = y)
    (le : ∀ x ∈ s, f x ≤ g (u x)) (nn : ∀ y ∈ t, 0 ≤ g y) :
    ∑ x ∈ s, f x ≤ ∑ y ∈ t, g y := by
  have inc : s.image u ⊆ t := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact map x hx
  exact (sum_le_sum le).trans ((sum_image (f:=g) inj).symm.le.trans
    (sum_le_sum_of_subset_of_nonneg inc (fun y hy _ => nn y hy)))

theorem theta (n : ℕ) :
    ∑ p ∈ range (n+1) with p.Prime, Real.log p ≤ (n:ℝ)*Real.log 4 := by
  have h : (primorial n : ℝ) ≤ (4:ℝ)^n := by exact_mod_cast primorial_le_four_pow n
  have p : (0:ℝ) < primorial n := by exact_mod_cast primorial_pos n
  have l := Real.log_le_log p h
  unfold primorial at l
  rw [Nat.cast_prod,Real.log_prod,Real.log_pow] at l
  · exact l
  · exact fun x hx => by exact_mod_cast (mem_filter.mp hx).2.ne_zero

theorem line_theta (N h : ℕ) :
    ∑ a ∈ primePairs N h, Real.log a.1 ≤ (N:ℝ)*Real.log 4 := by
  refine (sum_push Prod.fst ?_ ?_ (fun _ _ => le_rfl) ?_).trans (theta N)
  · intro a ha
    obtain ⟨eq,hp,_⟩ := mem_filter.mp ha
    have e := (mem_filter.mp eq).2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
  · intro a ha b hb e
    have a' := (mem_filter.mp (mem_filter.mp ha).1).2
    have b' := (mem_filter.mp (mem_filter.mp hb).1).2
    exact Prod.ext e (by omega)
  · intro p hp
    exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)

theorem edge_score {w : ℕ → ℝ} (hw : ValidWeight w) {N : ℕ} (hn : 2 ≤ N)
    (t : Index) : score N w t ≤ 1250 * Real.log 4 * Real.log N := by
  have n : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have l := Real.log_pos n
  have pos : (0:ℝ) < N := by linarith
  let k := 1250 * Real.log N / N
  have bound (a : Pair) (h : a ∈ primePairs N (shift t)) :
      wt N w (ijOf t) a ≤ Real.log a.1 * k := by
    obtain ⟨eq,hp,hq,_⟩ := mem_filter.mp h
    have e := (mem_filter.mp eq).2
    have p : (1:ℝ) < a.1 := by exact_mod_cast hp.one_lt
    have q : (1:ℝ) < a.2 := by exact_mod_cast hq.one_lt
    have lp := Real.log_pos p
    have lq := Real.log_pos q
    have qle : Real.log a.2 ≤ Real.log N :=
      Real.log_le_log (by linarith) (by exact_mod_cast (show a.2 ≤ N by omega))
    unfold wt
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp,ArithmeticFunction.vonMangoldt_apply_prime hq]
    calc
      _ ≤ Real.log a.1 * 50 * (Real.log N * 50) / (2*N) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hw _).2 lp.le)
          (mul_le_mul qle (hw _).2 (hw _).1 l.le)
          (mul_nonneg lq.le (hw _).1) (by positivity)
      _ = _ := by unfold k; field_simp; ring
  refine (sum_le_sum bound).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (line_theta _ _) (by unfold k; positivity : 0 ≤ k)).trans_eq ?_
  unfold k
  field_simp

end
end R124.Paper
end

-- R124Analysis.Folding
section
namespace R124.Paper
open Finset
noncomputable section

def orderedPairScore (N : ℕ) (w : ℕ → ℝ) (u : Pair) := pairSum N w mang u 0

theorem two_nonneg {w : ℕ → ℝ} (hw : ValidWeight w) (N : ℕ) (u : Pair) :
    0 ≤ orderedPairScore N w u := sum_nonneg (fun _ _ => wt_nonneg hw _ _ _)

theorem wt_compare {w : ℕ → ℝ} (hw : ValidWeight w) {d : ℝ} (hd : 0 < d)
    (low : ∀ n, d ≤ w n) (N : ℕ) (i j a : Pair) :
    wt N w i a ≤ (2500/d^2) * wt N w j a := by
  have fw (x y z u : ℕ) : w x * w y ≤ 2500/d^2 * (w z * w u) := by
    have top := mul_le_mul (hw x).2 (hw y).2 (hw y).1 (by norm_num)
    have bot : d^2 ≤ w z * w u := by rw [sq]; exact mul_le_mul (low z) (low u) hd.le (hw z).1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right top (sq_nonneg d),bot]
  have rewriteWt (r : Pair) : wt N w r a =
      mang a.1 * mang a.2 / (2*N) * (w (a.1+2^r.1) * w (a.2+2^r.2)) := by
    unfold wt mang; ring
  rw [rewriteWt,rewriteWt,mul_left_comm (2500/d^2)]
  exact mul_le_mul_of_nonneg_left (fw _ _ _ _) (div_nonneg
    (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
    (by positivity))

theorem score_fold {w : ℕ → ℝ} (hw : ValidWeight w) {d : ℝ} (hd : 0 < d)
    (low : ∀ n, d ≤ w n) (N : ℕ) (t : Index) (u : Pair) (e : shift t = h2 u) :
    score N w t ≤ (2500/d^2) * orderedPairScore N w u := by
  unfold orderedPairScore score primePairs pairSum
  rw [e, Nat.add_zero, mul_sum]
  refine (sum_le_sum (fun a _ => wt_compare hw hd low N (ijOf t) u a)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun a _ _ => mul_nonneg (by positivity) (wt_nonneg hw N u a))

def carry (p : Pair) : Pair := (p.1+1,p.2)

def faceBound (N L : ℕ) (w : ℕ → ℝ) (d : ℝ) (p : Pair) : ℝ :=
  if p.1 < L then 2500/d^2 * orderedPairScore N w (carry p)
  else 1250 * Real.log 4 * Real.log N

theorem face_nn {w : ℕ → ℝ} (hw : ValidWeight w) {N : ℕ} (hn : 2 ≤ N)
    (L : ℕ) (d : ℝ) (p : Pair) : 0 ≤ faceBound N L w d p := by
  have h : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  unfold faceBound
  split
  · exact mul_nonneg (by positivity) (two_nonneg hw N _)
  · positivity

theorem face_le {w : ℕ → ℝ} (hw : ValidWeight w) {N : ℕ} (hn : 2 ≤ N)
    (L : ℕ) {d : ℝ} (hd : 0 < d) (low : ∀ n, d ≤ w n) (t : Index) (p : Pair)
    (e : shift t = h2 (carry p)) : score N w t ≤ faceBound N L w d p := by
  unfold faceBound
  split
  · exact score_fold hw hd low N _ _ e
  · exact edge_score hw hn t

theorem face_sum {w : ℕ → ℝ} (hw : ValidWeight w) {N : ℕ} (hn : 2 ≤ N)
    (L : ℕ) (d : ℝ) :
    ∑ p ∈ square L, faceBound N L w d p ≤
      2500/d^2 * ∑ p ∈ square L, orderedPairScore N w p +
        L * (1250 * Real.log 4 * Real.log N) := by
  let s := square L
  let b := s.filter (fun p => ¬p.1 < L)
  rw [← sum_filter_add_sum_filter_not _ (fun p : Pair => p.1 < L), mul_sum]
  apply add_le_add
  · refine sum_push carry ?_ ?_ ?_ (fun _ _ => mul_nonneg (by positivity) (two_nonneg hw N _))
    · rintro ⟨i,j⟩ h
      simp only [mem_filter,square,mem_product,box,mem_Icc] at h
      simp only [square,mem_product,box,mem_Icc,carry]
      omega
    · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ he
      simpa [carry] using he
    · intro p hp
      simp [faceBound,(mem_filter.mp hp).2]
  · have h : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hcard : (L:ℝ) * (1250 * Real.log 4 * Real.log N) =
        ((box L).card:ℝ) * (1250 * Real.log 4 * Real.log N) := by rw [card_box]
    rw [hcard]
    change ∑ p ∈ b, faceBound N L w d p ≤ ((box L).card:ℝ) * _
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_push Prod.snd ?_ ?_ ?_ (fun _ _ => by positivity)
    · exact fun _ hp => (mem_product.mp (mem_filter.mp hp).1).2
    · rintro ⟨i,j⟩ hi ⟨k,l⟩ hk he
      simp only [b,s,square,mem_filter,mem_product,box,mem_Icc] at hi hk
      exact Prod.ext (by dsimp; omega) he
    · intro p hp
      simp [faceBound,(mem_filter.mp hp).2]

theorem three_faces {w : ℕ → ℝ} (hw : ValidWeight w) {N : ℕ} (hn : 2 ≤ N)
    (L : ℕ) {d : ℝ} (hd : 0 < d) (low : ∀ n, d ≤ w n) :
    ∑ t ∈ cube L with ¬clean t, score N w t ≤ 3 * ∑ p ∈ square L, faceBound N L w d p := by
  let A := fun t : Index => t.1 = t.2.1
  let B := fun t : Index => t.1 = t.2.2
  let C := fun t : Index => t.2.1 = t.2.2
  let g := faceBound N L w d
  let v := score N w
  have push (P : Index → Prop) [DecidablePred P] (u : Index → Pair)
      (m : ∀ t ∈ cube L, u t ∈ square L)
      (inj : ∀ t s, P t → P s → u t = u s → t = s)
      (eq : ∀ t, P t → shift t = h2 (carry (u t))) :
      ∑ t ∈ cube L with P t, v t ≤ ∑ p ∈ square L, g p := by
    exact sum_push u (fun t ht => m t (mem_filter.mp ht).1)
      (fun t ht s hs => inj t s (mem_filter.mp ht).2 (mem_filter.mp hs).2)
      (fun t ht => face_le hw hn L hd low t (u t) (eq t (mem_filter.mp ht).2))
      (fun _ _ => face_nn hw hn _ _ _)
  have a := push A (fun t => (t.1,t.2.2))
    (fun t ht => mem_product.mpr ⟨(mem_product.mp ht).1,(mem_product.mp (mem_product.mp ht).2).2⟩)
    (by rintro ⟨i,j,k⟩ ⟨l,m,n⟩; simp [A]; intros; omega)
    (by rintro ⟨i,j,k⟩ h; change i = j at h; subst j; simp [shift,h2,carry,pow_succ]; ring)
  have b := push B (fun t => (t.1,t.2.1))
    (fun t ht => mem_product.mpr ⟨(mem_product.mp ht).1,(mem_product.mp (mem_product.mp ht).2).1⟩)
    (by rintro ⟨i,j,k⟩ ⟨l,m,n⟩; simp [B]; intros; omega)
    (by rintro ⟨i,j,k⟩ h; change i = k at h; subst k; simp [shift,h2,carry,pow_succ]; ring)
  have c := push C (fun t => (t.2.1,t.1))
    (fun t ht => mem_product.mpr ⟨(mem_product.mp (mem_product.mp ht).2).1,(mem_product.mp ht).1⟩)
    (by rintro ⟨i,j,k⟩ ⟨l,m,n⟩; simp [C]; intros; omega)
    (by rintro ⟨i,j,k⟩ h; change j = k at h; subst k; simp [shift,h2,carry,pow_succ]; ring)
  refine le_trans ?_ ((add_le_add (add_le_add a b) c).trans_eq (by unfold g; ring))
  rw [sum_filter, sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum (fun t _ => ?_)
  have nv := (score_bounds hw N t).1
  dsimp only [clean,A,B,C,v]
  by_cases h1 : t.1 = t.2.1 <;> by_cases h2 : t.1 = t.2.2 <;> by_cases h3 : t.2.1 = t.2.2 <;>
    simp only [h1,h2,h3,ne_eq,not_true_eq_false,not_false_eq_true,
      and_false,and_true,ite_true,ite_false] <;> (first | linarith | grind)

end
end R124.Paper
end

-- R124Analysis.Existence
section
namespace R124.Paper
open Finset Filter Topology
noncomputable section

theorem clean_zero {N L : ℕ} (w : ℕ → ℝ) (h : ¬ Represents N L) :
    ∑ t ∈ cube L with clean t, score N w t = 0 := by
  refine sum_eq_zero (fun t ht => ?_)
  obtain ⟨hm,hc⟩ := mem_filter.mp ht
  obtain ⟨i,j,k,lo,ij,jk,up,eq,_⟩ := ordered hm hc
  have emp : primePairs N (shift t) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨p,q⟩ hpq
    obtain ⟨hh,hp,hq,ne⟩ := mem_filter.mp hpq
    have e := (mem_filter.mp hh).2
    refine h ⟨⟨p,q,i,j,k⟩, (prime_iff _).2 hp, (prime_iff _).2 hq, ne, lo, ij, jk, up,?_⟩
    change p+q+shift t = N at e
    dsimp
    rw [eq] at e
    omega
  simp [score,emp]

theorem no_rep_bound {N L : ℕ} {w : ℕ → ℝ} (hw : ValidWeight w)
    {d : ℝ} (hd : 0 < d) (low : ∀ n, d ≤ w n)
    (hn : 2 ≤ N) (hl : 10^13 ≤ (L:ℝ)) (hdL : 150 * (2500 / d^2) ≤ L)
    (logle : Real.log N ≤ 4 * L) (cost : deleteCost N ≤ 1/10000000)
    (h : ¬ Represents N L) :
    50 * V₃ N L w mang ≤ V₂ N L w mang + 1/100000 := by
  have lp : (0:ℝ) < L := by linarith only [hl]
  have pos : 0 < L := by exact_mod_cast lp
  have g : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have top : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have edge : (L:ℝ) * (1250 * Real.log 4 * Real.log N) ≤ 15000 * (L:ℝ)^2 := by
    have b := mul_le_mul (mul_le_mul_of_nonneg_left top (by norm_num : (0:ℝ) ≤ 1250))
      logle g (by norm_num)
    have c := mul_le_mul_of_nonneg_left b lp.le
    linarith only [c]
  let R := ∑ p ∈ square L, orderedPairScore N w p
  have nr : 0 ≤ R := sum_nonneg (fun _ _ => two_nonneg hw _ _)
  have int := mul_le_mul_of_nonneg_right hdL nr
  have boundary := mul_le_mul_of_nonneg_right hl (sq_nonneg (L:ℝ))
  have tot : ∑ t ∈ cube L, score N w t ≤
      3 * (2500 / d^2 * R + 15000 * (L:ℝ)^2) := by
    rw [← sum_filter_add_sum_filter_not _ clean, clean_zero w h,zero_add]
    exact (three_faces hw hn L hd low).trans (mul_le_mul_of_nonneg_left
      ((face_sum hw hn L d).trans (add_le_add le_rfl edge)) (by norm_num))
  have cmp : 50 * avg3 L (score N w) ≤ V₂ N L w mang + 1/200000 := by
    change 50 * ((∑ t ∈ cube L, score N w t)/(L:ℝ)^3) ≤ R / (L:ℝ)^2 + 1/200000
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (L:ℝ)^3),add_mul]
    have eq : R / (L:ℝ)^2 * (L:ℝ)^3 = R * L := by field_simp
    rw [eq]
    linarith only [tot,int,boundary,sq_nonneg (L:ℝ)]
  rw [show V₃ N L w mang = avg3 L (raw N w) from rfl]
  linarith only [raw_average hw (N:=N) pos,cmp,cost]

theorem existence_signed {w : ℕ → ℝ} (hw : ValidWeight w)
    {d : ℝ} (hd : 0 < d) (low : ∀ n, d ≤ w n)
    (hs : ∀ᶠ N in EvenLarge, (1:ℝ)/4000000 ≤ signed N (cutoff N) w mang) :
    ∀ᶠ N in EvenLarge, Represents N (cutoff N) := by
  have lim : Tendsto (fun n => (cutoff n:ℝ)) EvenLarge atTop :=
    (tendsto_natCast_atTop_atTop.comp cutoff_tendsto).mono_left inf_le_left
  have hc : ∀ᶠ N in EvenLarge, deleteCost N ≤ 1/10000000 :=
    (deleteCost_tendsto.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/10000000))).filter_mono
      inf_le_left
  have n : ∀ᶠ N in EvenLarge, 2 ≤ N := (eventually_ge_atTop 2).filter_mono inf_le_left
  filter_upwards [hs,n,lim.eventually_ge_atTop (10^13),lim.eventually_ge_atTop (150*(2500/d^2)),
    log_bound.filter_mono (show EvenLarge ≤ atTop from inf_le_left),hc] with N s hn hL hD hlog hcost
  by_contra bad
  have b := no_rep_bound hw hd low hn hL hD hlog hcost bad
  unfold signed at s
  linarith only [s,b]

theorem target_without_moments {w : ℕ → ℝ} (hw : ValidWeight w)
    {d : ℝ} (hd : 0 < d) (low : ∀ n, d ≤ w n)
    (m₂ : Upper (M₂ w) (1+0.00934))
    (m₃ : Upper (fun N => -M₃ w N) (-(1-0.00934)))
    (rows : RowBounds (U w) 0 bands) : ThreePowersTarget := by
  have rep := existence_signed hw hd low
    ((signed_lower m₂ m₃ rows).mono fun _ h => le_trans (by norm_num) h)
  obtain ⟨N₀,valid⟩ := eventually_atTop.mp (eventually_inf_principal.mp rep)
  exact ⟨N₀,fun N ge even => ⟨cutoff N,valid N ge even⟩⟩

end
end R124.Paper
end

-- R124Analysis.Weights
section
namespace R124.Paper.Local
open Finset
noncomputable section

def orbit (p d i x : ℕ) : Finset ℕ :=
  {k ∈ range d | 2^(i + 24*k) % p = x % p}

theorem cycle_pos {p d : ℕ} (h : validCycle (p,d) = true) : 0 < d := by
  simp only [validCycle, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem cycle_excludes {p d i k l : ℕ} (h : validCycle (p,d) = true)
    (hi : i < 24) (hk : k < l) (hl : l < d)
    (eq : 2^(i+24*k) ≡ 2^(i+24*l) [MOD p]) : False := by
  simp only [validCycle, Bool.and_eq_true, decide_eq_true_eq] at h
  have base : 2^(24*d) ≡ 1 [MOD p] := h.1.2
  have bad := of_decide_eq_true (List.all_eq_true.mp h.2 (l-k) (List.mem_range.mpr (by omega)))
  have hh := eq.mul_left (2 ^ (24*d-(i+24*k)))
  rw [← pow_add,← pow_add, show 24*d-(i+24*k)+(i+24*k) = 24*d by omega,
    show 24*d-(i+24*k)+(i+24*l) = 24*d+24*(l-k) by omega,pow_add] at hh
  have step := base.mul_right (2^(24*(l-k)))
  rw [one_mul] at step
  have got : 2^(24*(l-k)) ≡ 1 [MOD p] := step.symm.trans (hh.symm.trans base)
  exact bad.elim (by omega) (fun no => no got)

theorem orbit_card {p d i : ℕ} (h : validCycle (p,d) = true)
    (hi : i < 24) (x : ℕ) : #(orbit p d i x) ≤ 1 := by
  refine card_le_one.mpr ?_
  intro k hk l hl
  obtain ⟨klt,ke⟩ := mem_filter.mp hk
  obtain ⟨llt,le⟩ := mem_filter.mp hl
  rcases lt_trichotomy k l with kl|kl|kl
  · exact (cycle_excludes h hi kl (mem_range.mp llt) (ke.trans le.symm)).elim
  · exact kl
  · exact (cycle_excludes h hi kl (mem_range.mp klt) (le.trans ke.symm)).elim

def prob (J : Finset ℕ) (p d x : ℕ) : ℝ :=
  (∑ i ∈ J, (#(orbit p d i x) : ℝ)) / J.card / d

theorem prob_range {J : Finset ℕ} (hj : ∀ i ∈ J, i < 24) {p d : ℕ}
    (h : validCycle (p,d) = true) (x : ℕ) :
    0 ≤ prob J p d x ∧ prob J p d x ≤ 1 / (d:ℝ) := by
  unfold prob
  refine ⟨by positivity,div_le_div_of_nonneg_right ?_ (by positivity)⟩
  by_cases e : J.card = 0
  · simp [e]
  have pos : 0 < (J.card:ℝ) := by positivity
  apply (div_le_iff₀ pos).mpr
  calc
    _ ≤ ∑ _i ∈ J, (1:ℝ) := sum_le_sum (fun i hi => by exact_mod_cast orbit_card h (hj i hi) x)
    _ = _ := by simp

def contribution (J : Finset ℕ) (x : ℕ) : List (ℕ × ℕ) → List ℕ → ℝ
  | (p,d)::rs,c::cs => c * prob J p d x + contribution J x rs cs
  | _,_ => 0

theorem contribution_range {J : Finset ℕ} (hj : ∀ i ∈ J, i < 24)
    (x : ℕ) {rs : List (ℕ × ℕ)} (h : rs.all validCycle = true) (cs : List ℕ) :
    0 ≤ contribution J x rs cs ∧ contribution J x rs cs ≤ (envelope rs cs:ℝ) := by
  induction rs generalizing cs with
  | nil => cases cs <;> simp [contribution,envelope]
  | cons r rs ih =>
    obtain ⟨p,d⟩ := r
    cases cs with
    | nil => simp [contribution,envelope]
    | cons c cs =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨hc,hr⟩ := h
      obtain ⟨l,u⟩ := prob_range hj hc x
      obtain ⟨lo,up⟩ := ih hr cs
      have hd := cycle_pos hc
      have le : (c:ℝ) * prob J p d x ≤ ↑(c / d + 1 : ℕ) := by
        refine (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg c)).trans ?_
        rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm]
        exact_mod_cast (Nat.lt_mul_div_succ c hd).le
      rw [contribution,envelope,Nat.cast_add]
      exact ⟨add_nonneg (mul_nonneg (by positivity) l) lo,add_le_add le up⟩

def unscaled (J : Finset ℕ) (r : Coeff) (x : ℕ) : ℝ :=
  ((r.base:ℝ) + contribution J x cycles r.coef) / 1000000

theorem unscaled_range {J : Finset ℕ} (hj : ∀ i ∈ J, i < 24)
    {r : Coeff} (h : r ∈ coeffs) (x : ℕ) :
    0.068612 ≤ unscaled J r x ∧ unscaled J r x ≤ 46 := by
  have c := List.all_eq_true.mp checkedTable.2 r h
  simp only [validRow,decide_eq_true_eq] at c
  have a : (68612:ℝ) ≤ r.base := by exact_mod_cast c.2.1
  have b : (r.base:ℝ) + envelope cycles r.coef ≤ 46000000 := by exact_mod_cast c.2.2
  obtain ⟨e,f⟩ := contribution_range hj x checkedCycles.2 r.coef
  unfold unscaled
  constructor <;> linarith

end
end R124.Paper.Local
end

-- R124Port.Axes
section
namespace R124.Paper.Moment
open Local

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
structure Axis where
  p : ℕ
  d : ℕ
  g : ℕ
  j : ℕ

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
def Axis.pair (a : Axis) := (a.p,a.d)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
def scale : ℕ := 14199906192915602862783833860265872083438640558532548479812810719014976052302308008315657420957840050010409950472797789009837534811359445233089491149001332074122240000000

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
def axes : List Axis := [
  ⟨11,5,2,2⟩,
  ⟨19,3,6,2⟩,
  ⟨23,11,1,5⟩,
  ⟨29,7,4,1⟩,
  ⟨31,5,1,1⟩,
  ⟨37,3,12,1⟩,
  ⟨41,5,4,4⟩,
  ⟨43,7,2,4⟩,
  ⟨47,23,1,22⟩,
  ⟨53,13,4,2⟩,
  ⟨59,29,2,12⟩,
  ⟨61,5,12,2⟩,
  ⟨67,11,6,8⟩,
  ⟨71,35,1,16⟩,
  ⟨73,3,3,1⟩,
  ⟨79,13,3,8⟩,
  ⟨83,41,2,17⟩,
  ⟨89,11,1,5⟩,
  ⟨97,2,24,1⟩,
  ⟨101,25,4,4⟩,
  ⟨103,17,3,2⟩,
  ⟨107,53,2,22⟩,
  ⟨109,3,12,1⟩,
  ⟨113,7,4,1⟩,
  ⟨127,7,1,2⟩,
  ⟨131,65,2,27⟩,
  ⟨137,17,4,14⟩,
  ⟨139,23,6,17⟩,
  ⟨149,37,4,6⟩,
  ⟨151,5,3,3⟩,
  ⟨157,13,4,2⟩,
  ⟨163,27,6,20⟩,
  ⟨167,83,1,38⟩,
  ⟨173,43,4,7⟩,
  ⟨179,89,2,37⟩,
  ⟨181,15,12,7⟩,
  ⟨191,95,1,91⟩,
  ⟨193,4,24,3⟩,
  ⟨197,49,4,8⟩,
  ⟨199,33,3,4⟩,
  ⟨211,35,6,26⟩,
  ⟨223,37,1,20⟩,
  ⟨227,113,2,47⟩,
  ⟨229,19,4,3⟩,
  ⟨233,29,1,6⟩,
  ⟨239,119,1,114⟩,
  ⟨241,1,24,0⟩,
  ⟨251,25,2,2⟩,
  ⟨257,2,8,1⟩,
  ⟨263,131,1,60⟩,
  ⟨269,67,4,11⟩,
  ⟨271,45,3,28⟩,
  ⟨277,23,4,19⟩,
  ⟨281,35,2,32⟩,
  ⟨283,47,2,43⟩,
  ⟨293,73,4,12⟩,
  ⟨307,17,6,4⟩,
  ⟨311,155,1,71⟩,
  ⟨313,13,12,6⟩,
  ⟨317,79,4,13⟩,
  ⟨331,5,6,1⟩,
  ⟨337,7,3,6⟩,
  ⟨347,173,2,72⟩,
  ⟨349,29,12,14⟩,
  ⟨353,11,8,7⟩,
  ⟨359,179,1,82⟩,
  ⟨367,61,3,38⟩,
  ⟨373,31,12,15⟩,
  ⟨379,63,6,47⟩,
  ⟨383,191,1,183⟩,
  ⟨389,97,4,16⟩,
  ⟨397,11,4,9⟩,
  ⟨401,25,8,8⟩,
  ⟨409,17,12,8⟩,
  ⟨419,209,2,87⟩,
  ⟨421,35,12,17⟩,
  ⟨431,43,1,34⟩,
  ⟨433,3,24,2⟩,
  ⟨439,73,1,3⟩,
  ⟨443,221,2,92⟩,
  ⟨449,28,8,9⟩,
  ⟨457,19,4,3⟩,
  ⟨461,115,4,19⟩,
  ⟨463,77,3,48⟩,
  ⟨467,233,2,97⟩,
  ⟨479,239,1,229⟩,
  ⟨487,81,3,10⟩,
  ⟨499,83,2,76⟩,
  ⟨503,251,1,115⟩,
  ⟨521,65,4,54⟩,
  ⟨569,71,4,59⟩,
  ⟨571,19,6,14⟩,
  ⟨577,6,24,5⟩,
  ⟨593,37,4,6⟩,
  ⟨599,299,1,137⟩,
  ⟨601,25,1,1⟩,
  ⟨607,101,3,63⟩,
  ⟨617,77,2,32⟩,
  ⟨631,15,3,13⟩,
  ⟨641,8,8,5⟩,
  ⟨643,107,2,98⟩,
  ⟨647,323,1,148⟩,
  ⟨673,2,24,1⟩,
  ⟨683,11,2,10⟩,
  ⟨691,115,2,67⟩,
  ⟨719,359,1,344⟩,
  ⟨727,121,1,5⟩,
  ⟨733,61,4,10⟩,
  ⟨739,41,6,10⟩,
  ⟨743,371,1,170⟩,
  ⟨751,125,3,78⟩,
  ⟨761,95,4,79⟩,
  ⟨769,16,24,15⟩,
  ⟨809,101,4,84⟩,
  ⟨811,45,6,11⟩,
  ⟨823,137,3,17⟩,
  ⟨839,419,1,192⟩,
  ⟨857,107,4,89⟩,
  ⟨863,431,1,413⟩,
  ⟨881,55,1,16⟩,
  ⟨887,443,1,203⟩,
  ⟨911,91,1,72⟩,
  ⟨919,51,3,19⟩,
  ⟨929,58,8,19⟩,
  ⟨937,39,3,34⟩,
  ⟨953,17,4,14⟩,
  ⟨971,97,2,8⟩,
  ⟨997,83,4,69⟩,
  ⟨1013,23,4,19⟩,
  ⟨1021,85,4,14⟩,
  ⟨1033,43,6,32⟩,
  ⟨1049,131,2,120⟩,
  ⟨1051,175,2,102⟩,
  ⟨1069,89,4,74⟩,
  ⟨1093,91,4,15⟩,
  ⟨1097,137,2,57⟩,
  ⟨1103,29,1,6⟩,
  ⟨1153,12,24,11⟩,
  ⟨1163,83,2,76⟩,
  ⟨1181,59,4,49⟩,
  ⟨1193,149,2,62⟩,
  ⟨1201,25,12,12⟩,
  ⟨1217,19,8,6⟩,
  ⟨1249,13,12,6⟩,
  ⟨1289,161,1,114⟩,
  ⟨1321,5,12,2⟩,
  ⟨1327,221,1,46⟩,
  ⟨1399,233,1,165⟩,
  ⟨1423,79,3,69⟩,
  ⟨1429,7,12,3⟩,
  ⟨1433,179,1,82⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
def Axis.valid (a : Axis) : Bool :=
  decide (a.p.Prime ∧ Nat.Coprime 2 a.p ∧ 0 < a.g ∧ a.g ≤ 24 ∧
    2^(a.g+24*a.j) % a.p = 1 % a.p ∧ Nat.Coprime 23205 a.p) &&
  validCycle a.pair &&
  (List.range 24).all (fun i => decide (a.g ∣ i ∨ 2^(a.d*i) % a.p ≠ 1 % a.p)) &&
  (List.range 24).all (fun i => decide ((i+1)*a.d*(a.p-1) ∣ scale))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
def modulus (rs : List Axis) := (rs.map Axis.p).prod

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
def valid : List Axis → Bool
  | [] => true
  | a :: rs => a.valid && decide (a.p.Coprime (modulus rs)) && valid rs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
theorem axes_checked : valid axes = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
theorem axes_eq : axes.map Axis.pair = cycles := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
theorem scale_pos : 0 < scale := by decide +kernel

end R124.Paper.Moment
end

-- R124Port.Supports
section
namespace R124.Paper.Moment
open Local Finset
noncomputable section

set_option maxHeartbeats 600000 in
structure Good (a : Axis) : Prop where
  prime : a.p.Prime
  odd : Nat.Coprime 2 a.p
  gpos : 0 < a.g
  gle : a.g ≤ 24
  witness : 2^(a.g+24*a.j) ≡ 1 [MOD a.p]
  core : Nat.Coprime 23205 a.p
  cycle : validCycle (a.p,a.d) = true
  check : ∀ i < 24, 2^(a.d*i) ≡ 1 [MOD a.p] → a.g ∣ i
  clear : ∀ m, 0 < m → m ≤ 24 → m*a.d*(a.p-1) ∣ scale

set_option maxHeartbeats 600000 in
theorem good_of_valid {a : Axis} (ha : a.valid = true) : Good a := by
  simp only [Axis.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at ha
  obtain ⟨⟨⟨⟨p,t,g,b,w,u⟩,c⟩,v⟩,d⟩ := ha
  refine ⟨p,t,g,b,w,u,c,fun i hi eq => (v i hi).resolve_right (fun h => h eq),?_⟩
  rintro (_|m) h hm
  · omega
  · exact d m (by omega)

set_option maxHeartbeats 600000 in
theorem valid_cons {a : Axis} {rs : List Axis} (h : valid (a :: rs) = true) :
    Good a ∧ a.p.Coprime (modulus rs) ∧ valid rs = true := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨good_of_valid h.1.1,h.1.2,h.2⟩

variable {a : Axis}

set_option maxHeartbeats 600000 in
theorem Good.period (h : Good a) : 2^(24*a.d) ≡ 1 [MOD a.p] := by
  have e := h.cycle
  simp only [validCycle, Bool.and_eq_true,decide_eq_true_eq] at e
  exact e.1.2

set_option maxHeartbeats 600000 in
theorem Good.dpos (h : Good a) : 0 < a.d := cycle_pos h.cycle

set_option maxHeartbeats 600000 in
def points (a : Axis) (i : ℕ) : Finset ℕ :=
  (range a.d).image (fun k => 2^(i+24*k) % a.p)

set_option maxHeartbeats 600000 in
theorem Good.size (h : Good a) {i : ℕ} (hi : i < 24) :
    #(points a i) = a.d := by
  unfold points
  rw [card_image_of_injOn,card_range]
  intro k hk l hl e
  rcases lt_trichotomy k l with kl|kl|kl
  · exact (cycle_excludes h.cycle hi kl (mem_range.mp hl) e).elim
  · exact kl
  · exact (cycle_excludes h.cycle hi kl (mem_range.mp hk) e.symm).elim

set_option maxHeartbeats 600000 in
theorem Good.sub (h : Good a) (i : ℕ) : points a i ⊆ range a.p := by
  intro x hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ h.prime.pos)

set_option maxHeartbeats 600000 in
theorem Good.any (h : Good a) (i k : ℕ) : 2^(i+24*k) % a.p ∈ points a i := by
  refine mem_image.mpr ⟨k % a.d,mem_range.mpr (Nat.mod_lt _ h.dpos),?_⟩
  have t := (h.period.pow (k/a.d)).mul_left (2^(i+24*(k % a.d)))
  rw [← pow_mul,← pow_add,one_pow,mul_one,
    show i+24*(k % a.d)+24*a.d*(k/a.d) = i+24*k by
      rw [mul_assoc 24,add_assoc,← mul_add,Nat.mod_add_div]] at t
  exact t.symm

set_option maxHeartbeats 600000 in
theorem Good.card (h : Good a) {i : ℕ} (hi : i < 24) (x : ℕ) :
    #(orbit a.p a.d i x) = if x % a.p ∈ points a i then 1 else 0 := by
  have e : (orbit a.p a.d i x).Nonempty ↔ x % a.p ∈ points a i := by
    simp only [Finset.Nonempty,orbit,mem_filter,points,mem_image]
  have l := orbit_card h.cycle hi x
  split
  · rename_i q; have := card_pos.mpr (e.mpr q); omega
  · rename_i q; exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (fun v => q (e.mp v)))

set_option maxHeartbeats 600000 in
theorem Good.same_of_dvd (h : Good a) {i j : ℕ} (hi : i < 24) (hj : j < 24)
    (ij : i ≤ j) (m : a.g ∣ j-i) : points a i = points a j := by
  refine eq_of_subset_of_card_le ?_ (by rw [h.size hi,h.size hj])
  obtain ⟨l,hl⟩ := m
  have eq : j = i + a.g*l := by omega
  intro y hy
  obtain ⟨k,_,rfl⟩ := mem_image.mp hy
  have t := (h.witness.pow l).mul_left (2^(i+24*k))
  rw [← pow_mul,← pow_add,one_pow,mul_one,
    show i+24*k+(a.g+24*a.j)*l = j+24*(k+a.j*l) by rw [eq]; ring] at t
  rw [← show 2^(j+24*(k+a.j*l)) % a.p = 2^(i+24*k) % a.p from t]
  exact h.any _ _

set_option maxHeartbeats 600000 in
theorem Good.dvd_of_meet (h : Good a) {i j x : ℕ} (hj : j < 24) (ij : i ≤ j)
    (hx : x ∈ points a i) (hy : x ∈ points a j) : a.g ∣ j-i := by
  obtain ⟨k,_,e⟩ := mem_image.mp hx
  obtain ⟨l,_,f⟩ := mem_image.mp hy
  have z : 2^(i+24*k) ≡ 2^(j+24*l) [MOD a.p] := e.trans f.symm
  have t (b c : ℕ) : (2^(b+24*c))^a.d ≡ 2^(a.d*b) [MOD a.p] := by
    have r := (h.period.pow c).mul_left (2^(a.d*b))
    rw [← pow_mul,← pow_add,one_pow,mul_one] at r
    rw [← pow_mul,show (b+24*c)*a.d = a.d*b+24*a.d*c by ring]
    exact r
  have q := (t j l).symm.trans ((z.pow a.d).symm.trans (t i k))
  apply h.check _ (by omega)
  apply Nat.ModEq.cancel_left_of_coprime (h.odd.pow_left (a.d*i)).symm
  rw [← pow_add,← mul_add,Nat.add_sub_of_le ij,mul_one]
  exact q

set_option maxHeartbeats 600000 in
theorem Good.same (h : Good a) {i j : ℕ} (hi : i < 24) (hj : j < 24)
    (e : i % a.g = j % a.g) : points a i = points a j := by
  rcases le_total i j with ij|ji
  · exact h.same_of_dvd hi hj ij ((Nat.modEq_iff_dvd' ij).mp e)
  · exact (h.same_of_dvd hj hi ji ((Nat.modEq_iff_dvd' ji).mp e.symm)).symm

set_option maxHeartbeats 600000 in
theorem Good.meet (h : Good a) {i j x : ℕ} (hi : i < 24) (hj : j < 24)
    (hx : x ∈ points a i) (hy : x ∈ points a j) : i % a.g = j % a.g := by
  rcases le_total i j with ij|ji
  · exact (Nat.modEq_iff_dvd' ij).mpr (h.dvd_of_meet hj ij hx hy)
  · exact ((Nat.modEq_iff_dvd' ji).mpr (h.dvd_of_meet hi ji hy hx)).symm

set_option maxHeartbeats 600000 in
theorem Good.one (h : Good a) {i : ℕ} (hi : i < 24) :
    1 ∈ points a i ↔ i % a.g = 0 := by
  have t : 1 ∈ points a 0 := by simpa [Nat.mod_eq_of_lt h.prime.one_lt] using h.any 0 0
  constructor
  · intro v; simpa using h.meet hi (by decide) v t
  · intro v; rw [h.same hi (j:=0) (by decide) (by simpa using v)]; exact t

end
end R124.Paper.Moment
end

-- R124Analysis.Masks
section
namespace R124.Paper.Local
def allowed (x i : Nat) : Bool := Nat.gcd (x + 23205 - (2^i % 23205)) 23205 == 1

def mask (x : Nat) : Nat :=
  (List.range 24).foldr (fun i n => if allowed x i then 2*n+1 else 2*n) 0

def canonical (m : Nat) : Nat :=
  (List.range 24).foldl (fun a i =>
    min a (((m <<< i) ||| (m >>> (24-i))) &&& 16777215)) m

def lookup (x : Nat) : Option Coeff :=
  let m := canonical (mask x)
  coeffs.find? (fun r => r.mask == m)

def covered (x : Nat) := ((List.range 24).any (allowed x)) && (lookup x).isSome

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def maskBlock (j : Nat) : Bool :=
  (List.range 1024).all fun i => covered (1024*j+i)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block0 : maskBlock 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block1 : maskBlock 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block2 : maskBlock 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block3 : maskBlock 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block4 : maskBlock 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block5 : maskBlock 5 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block6 : maskBlock 6 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block7 : maskBlock 7 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block8 : maskBlock 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block9 : maskBlock 9 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block10 : maskBlock 10 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block11 : maskBlock 11 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block12 : maskBlock 12 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block13 : maskBlock 13 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block14 : maskBlock 14 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block15 : maskBlock 15 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block16 : maskBlock 16 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block17 : maskBlock 17 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block18 : maskBlock 18 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block19 : maskBlock 19 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block20 : maskBlock 20 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block21 : maskBlock 21 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block22 : maskBlock 22 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem block_ok {j : Nat} (hj : j < 23) : maskBlock j = true := by
  by_cases h0 : j = 0
  · subst j; exact block0
  by_cases h1 : j = 1
  · subst j; exact block1
  by_cases h2 : j = 2
  · subst j; exact block2
  by_cases h3 : j = 3
  · subst j; exact block3
  by_cases h4 : j = 4
  · subst j; exact block4
  by_cases h5 : j = 5
  · subst j; exact block5
  by_cases h6 : j = 6
  · subst j; exact block6
  by_cases h7 : j = 7
  · subst j; exact block7
  by_cases h8 : j = 8
  · subst j; exact block8
  by_cases h9 : j = 9
  · subst j; exact block9
  by_cases h10 : j = 10
  · subst j; exact block10
  by_cases h11 : j = 11
  · subst j; exact block11
  by_cases h12 : j = 12
  · subst j; exact block12
  by_cases h13 : j = 13
  · subst j; exact block13
  by_cases h14 : j = 14
  · subst j; exact block14
  by_cases h15 : j = 15
  · subst j; exact block15
  by_cases h16 : j = 16
  · subst j; exact block16
  by_cases h17 : j = 17
  · subst j; exact block17
  by_cases h18 : j = 18
  · subst j; exact block18
  by_cases h19 : j = 19
  · subst j; exact block19
  by_cases h20 : j = 20
  · subst j; exact block20
  by_cases h21 : j = 21
  · subst j; exact block21
  by_cases h22 : j = 22
  · subst j; exact block22
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem covered_all (x : Nat) (hx : x < 23205) : covered x = true := by
  have hh := block_ok (j := x/1024) (by omega)
  have b := List.all_eq_true.mp hh (x % 1024) (List.mem_range.mpr (by omega))
  simpa only [Nat.div_add_mod] using b

end R124.Paper.Local
end

-- R124Port.CoreMove
section
namespace R124.Paper.Local

def step (i : Nat) := (i+1) % 24

def rotOK (x : Nat) : Bool :=
  (canonical (mask x) == canonical (mask ((2*x) % 23205))) &&
    (List.range 24).all fun i => allowed x i == allowed ((2*x) % 23205) (step i)

def rotationBlock (j : Nat) : Bool :=
  (List.range 1024).all fun i => rotOK (1024*j+i)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation0 : rotationBlock 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation1 : rotationBlock 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation2 : rotationBlock 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation3 : rotationBlock 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation4 : rotationBlock 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation5 : rotationBlock 5 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation6 : rotationBlock 6 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation7 : rotationBlock 7 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation8 : rotationBlock 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation9 : rotationBlock 9 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation10 : rotationBlock 10 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation11 : rotationBlock 11 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation12 : rotationBlock 12 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation13 : rotationBlock 13 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation14 : rotationBlock 14 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation15 : rotationBlock 15 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation16 : rotationBlock 16 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation17 : rotationBlock 17 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation18 : rotationBlock 18 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation19 : rotationBlock 19 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation20 : rotationBlock 20 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation21 : rotationBlock 21 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation22 : rotationBlock 22 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation_ok {j : Nat} (hj : j < 23) : rotationBlock j = true := by
  by_cases h0 : j = 0
  · subst j; exact rotation0
  by_cases h1 : j = 1
  · subst j; exact rotation1
  by_cases h2 : j = 2
  · subst j; exact rotation2
  by_cases h3 : j = 3
  · subst j; exact rotation3
  by_cases h4 : j = 4
  · subst j; exact rotation4
  by_cases h5 : j = 5
  · subst j; exact rotation5
  by_cases h6 : j = 6
  · subst j; exact rotation6
  by_cases h7 : j = 7
  · subst j; exact rotation7
  by_cases h8 : j = 8
  · subst j; exact rotation8
  by_cases h9 : j = 9
  · subst j; exact rotation9
  by_cases h10 : j = 10
  · subst j; exact rotation10
  by_cases h11 : j = 11
  · subst j; exact rotation11
  by_cases h12 : j = 12
  · subst j; exact rotation12
  by_cases h13 : j = 13
  · subst j; exact rotation13
  by_cases h14 : j = 14
  · subst j; exact rotation14
  by_cases h15 : j = 15
  · subst j; exact rotation15
  by_cases h16 : j = 16
  · subst j; exact rotation16
  by_cases h17 : j = 17
  · subst j; exact rotation17
  by_cases h18 : j = 18
  · subst j; exact rotation18
  by_cases h19 : j = 19
  · subst j; exact rotation19
  by_cases h20 : j = 20
  · subst j; exact rotation20
  by_cases h21 : j = 21
  · subst j; exact rotation21
  by_cases h22 : j = 22
  · subst j; exact rotation22
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem rotation_all (x : Nat) (hx : x < 23205) : rotOK x = true := by
  have hh := rotation_ok (j := x/1024) (by omega)
  have b := List.all_eq_true.mp hh (x % 1024) (List.mem_range.mpr (by omega))
  simpa only [Nat.div_add_mod] using b

end R124.Paper.Local
end

-- R124Analysis.Reflection
section
namespace R124.Paper.Local
open Finset Filter
noncomputable section

variable {q : ℕ} [NeZero q]

def corr (f : ZMod q → ℝ) (a : ZMod q) :=
  (∑ x, f x * f (a-x)) / q

theorem reflect (f : ZMod q → ℝ) (a : ZMod q) :
    (∑ x, f (a-x)) = ∑ x, f x :=
  (Equiv.subLeft a).sum_comp f

theorem correlation {f : ZMod q → ℝ} {B : ℝ} (a : ZMod q)
    (mean : ∑ x, f x = q) (energy : ∑ x, f x ^ 2 ≤ B * q) :
    2 - B ≤ corr f a ∧ corr f a ≤ B := by
  have qp : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h1 := reflect f a
  have h2 := reflect (fun x => f x ^ 2) a
  have lo := sum_le_sum (s:=univ) (fun x _ =>
    (show 4*f x + 4*f (a-x) - 4 - (f x ^ 2 + f (a-x)^2) ≤ 2*(f x*f (a-x)) by
      nlinarith [sq_nonneg (f x + f (a-x) - 2)]))
  have hi := sum_le_sum (s:=univ) (fun x _ =>
    (show 2*(f x*f (a-x)) ≤ f x^2 + f (a-x)^2 by
      nlinarith [sq_nonneg (f x - f (a-x))]))
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    card_univ,ZMod.card, h2,h1,mean] at lo hi
  unfold corr
  rw [le_div_iff₀ qp, div_le_iff₀ qp]
  constructor <;> linarith only [lo,hi,energy]

def corr3 (f : ZMod q → ℝ) (N L : ℕ) :=
  (∑ k ∈ box L, corr f ((N:ZMod q) - 2^k)) / L

theorem corr3_lower {f : ZMod q → ℝ} {B : ℝ} (N : ℕ)
    {L : ℕ} (hl : 0 < L) (mean : ∑ x, f x = q) (energy : ∑ x, f x ^ 2 ≤ B * q) :
    2 - B ≤ corr3 f N L := by
  rw [corr3,le_div_iff₀ (by positivity : (0:ℝ) < L)]
  calc
    _ = ∑ _k ∈ box L, (2-B) := by simp; ring
    _ ≤ _ := sum_le_sum (fun k _ => (correlation ((N:ZMod q)-2^k) mean energy).1)

def Comparison (w : ℕ → ℝ) (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (ε : ℝ) : Prop :=
  (∑ x, f x = q) ∧ (∑ x, f x ^ 2 ≤ (1.00934+ε)*q) ∧
    ∀ᶠ N in EvenLarge, M₂ w N ≤ corr f N + ε ∧ corr3 f N (cutoff N) ≤ M₃ w N + ε

theorem two_main_terms {w : ℕ → ℝ} (models : ∀ ε : ℝ, 0 < ε →
    ∃ q : ℕ, ∃ _ : NeZero q, ∃ f : ZMod q → ℝ, Comparison w q f ε) :
    Upper (M₂ w) (1+0.00934) ∧ Upper (fun N => -M₃ w N) (-(1-0.00934)) := by
  constructor <;> intro ε he <;> obtain ⟨q,hq,f,m,e,approach⟩ :=
    models (ε/2) (by positivity)
  · filter_upwards [approach] with N h
    have upper := (correlation (N:ZMod q) m e).2
    linarith only [h.1,upper]
  · filter_upwards [approach,positive_cutoff] with N h hl
    have lower := corr3_lower N (by omega : 0 < cutoff N) m e
    linarith only [h.2,lower]

end
end R124.Paper.Local
end

-- R124Analysis.Density
section
namespace R124.Paper.Local
open Finset
noncomputable section

def localDensity (q H x : ℕ) : ℝ :=
  (q:ℝ) / Nat.totient q *
    ((#{i ∈ box H | Nat.Coprime (x + q - (2^i % q)) q} : ℝ) / H)

theorem translation_sum {q : ℕ} (hq : 0 < q) (a : ℕ) :
    ∑ x ∈ range q, (if Nat.Coprime (x+q-a % q) q then (1:ℝ) else 0) = (Nat.totient q : ℝ) := by
  let k := q-a % q
  let u := fun x : ℕ => (x+k) % q
  let f := fun x : ℕ => if q.Coprime x then (1:ℝ) else 0
  have ha := Nat.mod_lt a hq
  have hinj : ∀ x ∈ range q, ∀ y ∈ range q, u x = u y → x = y := by
    intro x hx y hy he
    have eq : x+k ≡ y+k [MOD q] := he
    have e : x % q = y % q := eq.add_right_cancel' k
    rwa [Nat.mod_eq_of_lt (mem_range.mp hx), Nat.mod_eq_of_lt (mem_range.mp hy)] at e
  have image : (range q).image u = range q := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ hq)
    · exact (card_image_of_injOn hinj).ge
  calc
    _ = ∑ x ∈ range q, f (u x) := by
      apply sum_congr rfl
      intro x _
      have e : u x ≡ x+k [MOD q] := Nat.mod_modEq _ _
      have id : x+q-a % q = x+k := by unfold k; omega
      have hh : Nat.Coprime (x+q-a % q) q ↔ q.Coprime (u x) := by
        rw [id, Nat.coprime_comm (n:=q), Nat.coprime_iff_gcd_eq_one,
          Nat.coprime_iff_gcd_eq_one, e.gcd_eq]
      simp only [f,hh]
    _ = ∑ x ∈ (range q).image u, f x := (sum_image hinj).symm
    _ = _ := by rw [image]; unfold f; rw [sum_boole, Nat.totient_eq_card_coprime]

theorem localDensity_sum {q H : ℕ} (hq : 0 < q) (hh : 0 < H) :
    ∑ x ∈ range q, localDensity q H x = (q:ℝ) := by
  have pos : (0:ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  simp only [localDensity,← sum_boole, ← mul_sum, ← sum_div]
  rw [sum_comm]
  simp_rw [translation_sum hq]
  rw [sum_const,nsmul_eq_mul,card_box]
  field_simp

theorem localDensity_nonneg (q H x : ℕ) : 0 ≤ localDensity q H x := by
  unfold localDensity; positivity

theorem normalized_range {q : ℕ} (hq : 0 < q) (g : ℕ → ℝ)
    {a b : ℝ} (bounds : ∀ x, a ≤ g x ∧ g x ≤ b) :
    a ≤ (∑ x ∈ range q, g x * localDensity q (Nat.totient q) x) / q ∧
    (∑ x ∈ range q, g x * localDensity q (Nat.totient q) x) / q ≤ b := by
  let f := localDensity q q.totient
  have h := localDensity_sum hq (Nat.totient_pos.mpr hq)
  have n : (0:ℝ) < q := by positivity
  rw [le_div_iff₀ n,div_le_iff₀ n]
  constructor
  · calc
      _ = ∑ x ∈ range q, a * f x := by rw [← mul_sum,h]
      _ ≤ _ := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (bounds x).1
        (localDensity_nonneg _ _ _))
  · calc
      _ ≤ ∑ x ∈ range q, b * f x := sum_le_sum (fun x _ =>
        mul_le_mul_of_nonneg_right (bounds x).2 (localDensity_nonneg _ _ _))
      _ = _ := by rw [← mul_sum,h]

end
end R124.Paper.Local
end

-- R124Analysis.Projection
section
namespace R124.Paper.Local
open Finset
noncomputable section

theorem avg_hom {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (π : G →* H) (onto : Function.Surjective π) (g : H → ℝ) :
    (∑ a : G, g (π a)) / Fintype.card G = (∑ b : H, g b) / Fintype.card H := by
  have inv (b : H) : (∑ a : G, g (π a * b)) = ∑ a : G, g (π a) := by
    obtain ⟨x,rfl⟩ := onto b
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight x) (fun a => g (π a))
  have h (a : G) : (∑ b : H, g (π a * b)) = ∑ b : H, g b :=
    Equiv.sum_comp (Equiv.mulLeft (π a)) g
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have s : (∑ a : G, ∑ b : H, g (π a * b)) = ∑ b : H, ∑ a : G, g (π a * b) := sum_comm
  simp only [inv,h,sum_const,card_univ,nsmul_eq_mul] at s
  linarith only [s]

theorem box_as_range (f : ℕ → ℝ) (t : ℕ) :
    ∑ i ∈ box t, f i = ∑ j ∈ range t, f (1+j) := by
  rw [box,← Finset.Ico_succ_right_eq_Icc,sum_Ico_eq_sum_range,show Order.succ t - 1 = t by rfl]

theorem average_period {f : ℕ → ℝ} {t m : ℕ} (ht : 0 < t) (hm : 0 < m)
    (dvd : t ∣ m) (per : ∀ i, f (i+t) = f i) :
    (∑ i ∈ box m, f i)/m = (∑ i ∈ box t, f i)/t := by
  have times (k : ℕ) : (∑ i ∈ box (t*k), f i) = k * ∑ i ∈ box t, f i := by
    simp_rw [box_as_range]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,add_comm (t*k),sum_range_add,Nat.cast_succ]
      have eq : (∑ j ∈ range (t*k), f (1+(t+j))) = ∑ j ∈ range (t*k), f (1+j) :=
        sum_congr rfl (fun j _ => by rw [show 1+(t+j) = (1+j)+t by omega,per])
      rw [eq,ih]
      ring
  obtain ⟨k,rfl⟩ := dvd
  rw [times,div_eq_div_iff (by positivity) (by positivity),Nat.cast_mul]
  ring

variable {d q : ℕ} [NeZero d] [NeZero q]

theorem sum_val (g : ℕ → ℝ) :
    (∑ x : ZMod q, g x.val) = ∑ a ∈ range q, g a := by
  exact sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr x.val_lt)
    (fun _ _ _ _ e => ZMod.val_injective q e)
    (fun a ha => ⟨(a:ZMod q),mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp ha)]⟩)
    (fun _ _ => rfl)

theorem shift_unit (x : ZMod q) (a : ℕ) :
    (x.val+q-a % q).Coprime q ↔ IsUnit (x - (a:ZMod q)) := by
  have t := Nat.mod_lt a (NeZero.pos q)
  rw [← ZMod.isUnit_iff_coprime, Nat.cast_sub (by omega : a % q ≤ x.val+q),
    Nat.cast_add,ZMod.natCast_self,ZMod.natCast_zmod_val,ZMod.natCast_mod,add_zero]

theorem sum_units (g : ZMod q → ℝ) (a : ℕ) :
    (∑ x : ZMod q, if (x.val+q-a % q).Coprime q then g x else 0) =
      ∑ u : (ZMod q)ˣ, g (u + (a:ZMod q)) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun u _ => (u : ZMod q)+a) ?_ ?_ ?_ (by intros; rfl)
  · intro u _
    apply mem_filter.mpr
    exact ⟨mem_univ _,(shift_unit _ _).mpr (by rw [add_sub_cancel_right]; exact u.isUnit)⟩
  · intro u _ v _ e
    exact Units.ext (add_right_cancel e)
  · intro x hx
    have h := (shift_unit x a).mp (mem_filter.mp hx).2
    exact ⟨h.unit,mem_univ _,by rw [h.unit_spec,sub_add_cancel]⟩

def unitAverage (g : ZMod q → ℝ) (i : ℕ) :=
  (∑ u : (ZMod q)ˣ, g (u + (2:ZMod q)^i)) / (q.totient:ℝ)

def mass (g : ZMod q → ℝ) :=
  (∑ x : ZMod q, g x * localDensity q q.totient x.val) / q

theorem mass_units (g : ZMod q → ℝ) :
    mass g = (∑ i ∈ box q.totient, unitAverage g i) / q.totient := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have ht : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have e (x : ZMod q) : g x * localDensity q q.totient x.val =
      ((∑ i ∈ box q.totient, if (x.val+q-2^i % q).Coprime q then g x else 0) *
      q) / q.totient / q.totient := by
    unfold localDensity
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    ring
  unfold mass
  simp_rw [e]
  rw [← sum_div,← sum_div,← sum_mul,sum_comm]
  simp_rw [sum_units, Nat.cast_pow,Nat.cast_ofNat,unitAverage]
  rw [← sum_div]
  field_simp

theorem unitAverage_project (h : d ∣ q) (g : ZMod d → ℝ) (i : ℕ) :
    unitAverage (fun x => g (ZMod.castHom h (ZMod d) x)) i = unitAverage g i := by
  have a := avg_hom (ZMod.unitsMap h) (ZMod.unitsMap_surjective h)
    (fun v => g ((v : ZMod d) + 2^i))
  simp only [ZMod.card_units_eq_totient,ZMod.unitsMap_val] at a
  unfold unitAverage
  simp only [map_add,map_pow,map_ofNat,ZMod.castHom_apply]
  exact a

theorem mass_project (h : d ∣ q) (odd : Nat.Coprime 2 d) (g : ZMod d → ℝ) :
    mass (fun x => g (ZMod.castHom h (ZMod d) x)) = mass g := by
  have two : (2:ZMod d)^d.totient = 1 := by
    let u := ZMod.unitOfCoprime 2 odd
    have t : u ^ d.totient = 1 := by rw [← ZMod.card_units_eq_totient,pow_card_eq_one]
    have s := congrArg (fun v : (ZMod d)ˣ => (v : ZMod d)) t
    simpa only [Units.val_pow_eq_pow_val,Units.val_one,u,ZMod.coe_unitOfCoprime,Nat.cast_ofNat] using s
  rw [mass_units,mass_units]
  simp_rw [unitAverage_project]
  apply average_period (Nat.totient_pos.mpr (NeZero.pos d)) (Nat.totient_pos.mpr (NeZero.pos q))
    (Nat.totient_dvd_of_dvd h)
  intro i
  simp [unitAverage,pow_add,two]

end
end R124.Paper.Local
end

-- R124Analysis.Scaling
section
namespace R124.Paper
open Finset Filter
noncomputable section

theorem pair_scale (N : ℕ) (w b : ℕ → ℝ) (ij : Pair) (r : ℕ) (c : ℝ) :
    pairSum N (fun n => w n / c) b ij r = pairSum N w b ij r / c^2 := by
  unfold pairSum
  rw [sum_div]
  apply sum_congr rfl
  intro a _
  unfold pairWt
  ring

theorem signed_scale (N L : ℕ) (w b : ℕ → ℝ) (c : ℝ) :
    signed N L (fun n => w n / c) b = signed N L w b / c^2 := by
  simp only [signed,V₂,V₃,avg3,pair_scale,← sum_div]
  ring

theorem exists_scaled {w : ℕ → ℝ}
    (hw : ∀ n, (0.001:ℝ) ≤ w n ∧ w n ≤ 700)
    (m₂ : Upper (M₂ w) (1+0.00934))
    (m₃ : Upper (fun N => -M₃ w N) (-(1-0.00934)))
    (rows : RowBounds (U w) 0 bands) :
    ∀ᶠ N in EvenLarge, Represents N (cutoff N) := by
  let v := fun n => w n / 14
  have hv : ValidWeight v := by
    intro n
    unfold v
    constructor <;> linarith [hw n]
  have low : ∀ n, 0.001/14 ≤ v n := fun n => div_le_div_of_nonneg_right (hw n).1 (by norm_num)
  apply existence_signed hv (by norm_num : (0:ℝ) < 0.001/14) low
  filter_upwards [signed_lower m₂ m₃ rows] with N h
  unfold v
  rw [signed_scale]
  linarith

end
end R124.Paper
end

-- R124Analysis.ActualWeight
section
namespace R124.Paper.Local
open Finset
noncomputable section

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
def indices (x : ℕ) : Finset ℕ := (range 24).filter (fun i => allowed (x % 23205) i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
private theorem choose_row (test : ℕ → Bool) (m : ℕ) (table : List Coeff)
    (h : ((List.range 24).any test && (table.find? (fun r => r.mask == m)).isSome) = true) :
    ((range 24).filter (fun i => test i)).Nonempty ∧
      ∃ r ∈ table, table.find? (fun r => r.mask == m) = some r := by
  simp only [Bool.and_eq_true,List.any_eq_true,Option.isSome_iff_exists] at h
  obtain ⟨⟨i,hi,ok⟩,r,hr⟩ := h
  exact ⟨⟨i,mem_filter.mpr ⟨mem_range.mpr (List.mem_range.mp hi),ok⟩⟩,
    r,List.mem_of_find?_eq_some hr,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
theorem selector (x : ℕ) :
    (indices x).Nonempty ∧ ∃ r ∈ coeffs, lookup (x % 23205) = some r := by
  unfold indices lookup
  have h := covered_all (x % 23205) (Nat.mod_lt _ (by decide))
  unfold covered lookup at h
  exact choose_row (allowed (x % 23205)) (canonical (mask (x % 23205))) coeffs h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
def w₀ (x : ℕ) : ℝ :=
  match lookup (x % 23205) with
  | some r => unscaled (indices x) r x
  | none => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
theorem w₀_range (x : ℕ) : 0.068612 ≤ w₀ x ∧ w₀ x ≤ 46 := by
  obtain ⟨r,hr,hl⟩ := (selector x).2
  unfold w₀
  rw [hl]
  exact unscaled_range (fun _ hi => mem_range.mp (mem_filter.mp hi).1) hr x

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
def W : ℕ := 23205 * (cycles.map Prod.fst).prod

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
def normalizer : ℝ :=
  (∑ x ∈ range W, w₀ x * localDensity W (Nat.totient W) x) / W

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
def weight (x : ℕ) := w₀ x / normalizer

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
private theorem weight_bounds_aux (f : ℕ → ℝ) (hf : ∀ x, 0.068612 ≤ f x ∧ f x ≤ 46)
    (b : ℝ) (h : 0.92 ≤ b) :
    ValidWeight (fun i => f i / b) ∧ ∃ d : ℝ, 0 < d ∧ ∀ n, d ≤ f n / b := by
  have pos : 0 < b := by linarith
  constructor
  · intro x
    obtain ⟨l,u⟩ := hf x
    exact ⟨div_nonneg (by linarith) pos.le,(div_le_iff₀ pos).mpr (by linarith)⟩
  · exact ⟨0.068612/b,by positivity,fun x =>
      div_le_div_of_nonneg_right (hf x).1 pos.le⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
theorem weight_bounds (h : 0.92 ≤ normalizer) :
    ValidWeight weight ∧ ∃ d : ℝ, 0 < d ∧ ∀ n, d ≤ weight n :=
  weight_bounds_aux w₀ w₀_range normalizer h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
theorem W_pos : 0 < W := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
theorem normalizer_range : 0.068612 ≤ normalizer ∧ normalizer ≤ 46 :=
  normalized_range W_pos w₀ w₀_range

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
theorem coarse {a b : ℝ} (ha : 0.068612 ≤ a ∧ a ≤ 46) (hb : 0.068612 ≤ b ∧ b ≤ 46) :
    0.001 ≤ a / b ∧ a / b ≤ 700 := by
  have bp : 0 < b := by linarith
  rw [le_div_iff₀ bp,div_le_iff₀ bp]
  constructor <;> linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
theorem actual_bounds (x : ℕ) : 0.001 ≤ weight x ∧ weight x ≤ 700 :=
  coarse (w₀_range x) normalizer_range

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
theorem target_weight
    (m₂ : Upper (M₂ weight) (1+0.00934))
    (m₃ : Upper (fun N => -M₃ weight N) (-(1-0.00934)))
    (rows : RowBounds (U weight) 0 bands) : ThreePowersTarget := by
  have rep := exists_scaled actual_bounds m₂ m₃ rows
  obtain ⟨N₀,valid⟩ := Filter.eventually_atTop.mp (Filter.eventually_inf_principal.mp rep)
  exact ⟨N₀,fun N ge even => ⟨cutoff N,valid N ge even⟩⟩

end
end R124.Paper.Local
end

-- R124Analysis.Periodic
section
namespace R124.Paper
open Finset Filter
noncomputable section
open Local

def profile (q : ℕ) [NeZero q] (x : ZMod q) :=
  weight x.val * localDensity q (Nat.totient q) x.val

namespace Local

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem W_odd : Nat.Coprime 2 W := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem contribution_period {x y : ℕ} {rs : List (ℕ × ℕ)}
    (eq : x ≡ y [MOD (rs.map Prod.fst).prod]) (J : Finset ℕ) (cs : List ℕ) :
    contribution J x rs cs = contribution J y rs cs := by
  induction rs generalizing cs with
  | nil => simp [contribution]
  | cons r rs ih =>
    obtain ⟨p,d⟩ := r
    simp only [List.map_cons,List.prod_cons] at eq
    cases cs with
    | nil => rfl
    | cons c cs =>
      have e : x % p = y % p := Nat.ModEq.of_dvd (dvd_mul_right p _) eq
      have f : prob J p d x = prob J p d y := by simp only [prob,orbit,e]
      rw [contribution,contribution,f,ih (Nat.ModEq.of_dvd (dvd_mul_left _ _) eq)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem w₀_period {x y : ℕ} (h : x ≡ y [MOD W]) : w₀ x = w₀ y := by
  have k : x % 23205 = y % 23205 := Nat.ModEq.of_dvd (dvd_mul_right 23205 _) h
  have e : indices x = indices y := by rw [indices,indices,k]
  unfold w₀
  rw [k]
  split
  · rw [unscaled,unscaled,e,
      contribution_period (Nat.ModEq.of_dvd (dvd_mul_left _ _) h)]
  · rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem weight_period {x y : ℕ} (h : x ≡ y [MOD W]) : weight x = weight y := by
  rw [weight,weight,w₀_period h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
private theorem mass_weight_aux (q : ℕ) [NeZero q] (w : ℕ → ℝ) (b : ℝ)
    (hb : b = (∑ x ∈ range q, w x * localDensity q (Nat.totient q) x) / q)
    (low : 0.068612 ≤ b) : mass (fun x : ZMod q => w x.val / b) = 1 := by
  have pos : 0 < b := by linarith
  have wp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have e := sum_val (q:=q) (fun a => w a * localDensity q q.totient a)
  have t : (∑ x : ZMod q, w x.val * localDensity q q.totient x.val) = b * q := by
    rw [e,hb,div_mul_cancel₀ _ wp.ne']
  unfold mass
  simp_rw [div_mul_eq_mul_div,← sum_div]
  rw [t,mul_comm b,mul_div_cancel_right₀ _ pos.ne',div_self wp.ne']

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
local instance : NeZero W := ⟨W_pos.ne'⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem mass_weight : mass (fun x : ZMod W => weight x.val) = 1 :=
  mass_weight_aux W w₀ normalizer rfl normalizer_range.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem profile_mean {q : ℕ} [NeZero q] (h : W ∣ q) :
    ∑ x : ZMod q, profile q x = (q:ℝ) := by
  have p : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have e (x : ZMod q) : weight ((ZMod.castHom h (ZMod W) x).val) = weight x.val := by
    apply weight_period
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,
      ZMod.natCast_val,ZMod.castHom_apply]
  have t := mass_project h W_odd (fun a => weight a.val)
  simp only [e,mass_weight] at t
  simpa only [profile,one_mul] using (div_eq_iff p.ne').mp t

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
def Accuracy (q : ℕ) [NeZero q] (ε : ℝ) : Prop :=
  (∑ x, profile q x ^ 2 ≤ (1.00934+ε)*q) ∧
  ∀ᶠ N in EvenLarge, M₂ weight N ≤ corr (profile q) N + ε ∧
    corr3 (profile q) N (cutoff N) ≤ M₃ weight N + ε

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem comparison_of_accuracy {q : ℕ} [NeZero q] {ε : ℝ}
    (h : W ∣ q) (a : Accuracy q ε) : Comparison weight q (profile q) ε :=
  ⟨profile_mean h,a⟩

end Local
end
end R124.Paper
end
