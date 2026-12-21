import Conjectures.Goldbach.LinnikThreeUnconditional.Divisor05
import Conjectures.Goldbach.LinnikThreeUnconditional.Identity

-- R124Port.PathsBranch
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
def switch : ℕ → Bool → Bool
  | 0,k => k
  | i+1,k => switch i (!k)

set_option maxHeartbeats 1600000 in
theorem scanned (T : Sample) (f : Signal) (i : ℕ) (k : Bool) (A : Point)
    (p : ℕ) (h : p ∈ T.P) (R : ℝ) :
    branch T f i k A p (loc T.N p) R =
    ∑ w ∈ words T.P i, if scan i k (loc T.N p) R (logs T.N w)
      then f (switch i k) (A ∪ marks i w) else 0 := by
  induction i generalizing k A p R with
  | zero =>
    simp [branch,words,marks,scan,switch]
  | succ i ih =>
    rw [branch,words_succ]
    by_cases t : active k R (loc T.N p)
    · rw [ite_eq_left t,before,sum_filter]
      refine sum_congr rfl fun q b => ?_
      have d := log_inc T.sample.big (T.sound _ b) (T.sound _ h)
      have e (w : Word) : logs T.N (link q w) 0 < loc T.N p ↔ q < p := d
      by_cases u : q < p
      · rw [ite_eq_left u,ih _ _ _ b]
        refine sum_congr rfl fun w m => ?_
        have g : insert q A ∪ marks i w = A ∪ insert q (marks i w) := by
          rw [insert_union,union_insert]
        simp only [scan,t,true_and,e,u,logs_link,switch,marks_succ,g]
        rfl
      simp [u,scan,e]
    simp [t,scan]

set_option maxHeartbeats 1600000 in
def selected (T : Sample) (r : ℕ) (p : StreamR → Prop) : Finset Word :=
  (words T.P r).filter (fun w => p (logs T.N w))

set_option maxHeartbeats 1600000 in
def tally (T : Sample) (r : ℕ) (p : StreamR → Prop) (v : Point → ℝ) :=
  ∑ w ∈ selected T r p, v (marks r w)

set_option maxHeartbeats 1600000 in
theorem prime_first {p : ℕ} (w : p ∈ T.P) :
    p ∈ mainBand T ↔ η < loc T.N p := by
  have u := T.eligible.mp w
  rw [mainBand,mem_band T.sample.big]
  exact ⟨fun g => g.2.2.1,fun g => ⟨u.1,u.2.1,g,u.2.2.2⟩⟩

set_option maxHeartbeats 1600000 in
theorem single_first {p : ℕ} (w : p ∈ T.P) :
    p ∈ band T.N T.d η y ↔ η < loc T.N p ∧ loc T.N p ≤ y := by
  have u := T.eligible.mp w
  rw [mem_band T.sample.big]
  exact ⟨fun g => g.2.2,fun g => ⟨u.1,u.2.1,g⟩⟩

set_option maxHeartbeats 1600000 in
theorem single_value (T : Sample) (f : Signal) (x : T.ξ ≤ η) (v : y ≤ Adapt.mu) (i : ℕ) :
    ∑ p ∈ band T.N T.d η y,
      branch T f i false {p} p (loc T.N p) (old (loc T.N p)) =
    tally T (i+1) (single i y) (f (switch i false)) := by
  rw [tally,selected,sum_filter,words_succ]
  symm
  refine sum_subset (s₁:=band T.N T.d η y) (s₂:=T.P)
    (fun p b => in_p x (subs v b)) ?_ |>.symm.trans ?_
  · intro p b h
    exact sum_eq_zero (fun w _ => ite_eq_right fun u =>
      h ((single_first b).mpr ⟨u.1,u.2.1⟩))
  refine sum_congr rfl fun p b => ?_
  have u := in_p x (subs v b)
  have a := (single_first u).mp b
  rw [scanned T f i _ _ _ u]
  refine sum_congr rfl fun w h => ?_
  have e : logs T.N (link p w) 0 = loc T.N p := rfl
  simp [single,e,a,logs_link,marks_succ]

end
end R124.Paper.Narrow.Placement
end

-- R124Port.PathsTotals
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
theorem triple_value (T : Sample) (f : Signal) (x : T.ξ ≤ η) (i : ℕ) :
    ∑ p ∈ mainBand T, ∑ q ∈ before T.P p, ∑ l ∈ before T.P q,
      branch T f i false (insert l (insert q {p})) l (loc T.N l)
        (reassigned (loc T.N p) (loc T.N q) (loc T.N l)) =
    tally T (i+3) (triple i) (f (switch i false)) := by
  rw [tally,selected,sum_filter,words_succ]
  symm
  refine sum_subset (s₁:=mainBand T) (s₂:=T.P) (fun _ b => in_p x b) ?_ |>.symm.trans ?_
  · intro p b h
    exact sum_eq_zero (fun w _ => ite_eq_right fun u => h ((prime_first b).mpr u.1))
  refine sum_congr rfl fun p b => ?_
  have g := in_p x b
  have u := (prime_first g).mp b
  rw [words_succ]
  refine sum_subset (s₁:=before T.P p) (s₂:=T.P) (filter_subset _ _) ?_ |>.symm.trans ?_
  · intro q c t
    have j := log_inc T.sample.big (T.sound q c) (T.sound p g)
    exact sum_eq_zero (fun w _ => ite_eq_right fun v => t (mem_filter.mpr ⟨c,j.mp v.2.1⟩))
  refine sum_congr rfl fun q c => ?_
  obtain ⟨d,a⟩ := mem_filter.mp c
  have h := (log_inc T.sample.big (T.sound q d) (T.sound p g)).mpr a
  rw [words_succ]
  refine sum_subset (s₁:=before T.P q) (s₂:=T.P) (filter_subset _ _) ?_ |>.symm.trans ?_
  · intro l t r
    have j := log_inc T.sample.big (T.sound l t) (T.sound q d)
    exact sum_eq_zero (fun w _ => ite_eq_right fun v => r (mem_filter.mpr ⟨t,j.mp v.2.2.1⟩))
  refine sum_congr rfl fun l k => ?_
  obtain ⟨t,r⟩ := mem_filter.mp k
  have j := (log_inc T.sample.big (T.sound l t) (T.sound q d)).mpr r
  rw [scanned T f i _ _ _ t]
  refine sum_congr rfl fun w _ => ?_
  have p₀ : logs T.N (link p (link q (link l w))) 0 = loc T.N p := rfl
  have p₁ : logs T.N (link p (link q (link l w))) 1 = loc T.N q := rfl
  have p₂ : logs T.N (link p (link q (link l w))) 2 = loc T.N l := rfl
  have o : insert p (insert q (insert l (marks i w))) =
      insert l (insert q {p}) ∪ marks i w := by ext; simp;tauto
  simp only [triple,p₀,p₁,p₂,u,h,j,true_and,logs_link3,marks_succ,o]

set_option maxHeartbeats 1600000 in
def picks (i : ℕ) (a : ℝ) (s : StreamR) : Prop := triple i s ∧ guard (i+3) a s
set_option maxHeartbeats 1600000 in
def companions (i : ℕ) (y a : ℝ) (s : StreamR) : Prop := single i y s ∧ guard (i+1) a s

set_option maxHeartbeats 1600000 in
theorem selected_guard (T : Sample) (d : ∀ v, ϕ v → Desc r v) (α : ℝ)
    (f : Signal) (k : Bool) :
    tally T r ϕ (window T.N α f k) =
      tally T r (fun v => ϕ v ∧ guard r α v) (f k) := by
  simp only [tally,selected,sum_filter]
  refine sum_congr rfl fun w h => ?_
  by_cases z : ϕ (logs T.N w)
  · simp only [z,true_and,window,ite_true,test_guard h (d _ z)]
  simp [z]

set_option maxHeartbeats 1600000 in
theorem prime_total (T : Sample) (f : Signal) (a : T.ξ ≤ η) (α : ℝ) :
    primeBlocks T (window T.N α f) =
      ∑ i ∈ range (Sample.depth T.ξ), tally T (i+3) (picks i α) (f (switch i false)) := by
  unfold primeBlocks trace3
  simp_rw [sum_comm (s:=before T.P _) (t:=range (Sample.depth T.ξ))]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (triple_value _ _ a i).trans
    (selected_guard T (fun _ => triple_desc) α f _)

set_option maxHeartbeats 1600000 in
theorem square_total (T : Sample) (f : Signal) (a : T.ξ ≤ η) (v : y ≤ Adapt.mu) (α : ℝ) :
    squareBlocks T y (window T.N α f) =
      ∑ i ∈ range (Sample.depth T.ξ), tally T (i+1) (companions i y α) (f (switch i false)) := by
  unfold squareBlocks chain
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (single_value _ _ a v i).trans
    (selected_guard T (fun _ => single_desc) α f _)

end
end R124.Paper.Narrow.Placement
end

-- R124Port.PathsRegular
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
structure Regular (T : Sample) (r : ℕ) (ϕ : StreamR → Prop) : Prop where
  order : ∀ v, ϕ v → Desc r v
  size : ∀ w ∈ selected T r ϕ, exponent T.N (marks r w) ≤ 0.598
  ready : ∀ w ∈ selected T r ϕ, Admissible T.N (marks r w)

set_option maxHeartbeats 1600000 in
def flag (N : ℕ) : Signal := fun _ A => if Admissible N A then 0 else 1

set_option maxHeartbeats 1600000 in
theorem flag_sum {g : ℕ → StreamR → Prop} {d l : ℕ}
    (e : ∑ i ∈ range l, tally T (i+d) (g i) (flag T.N (switch i false)) = 0)
    (u : i ∈ range l) (t : w ∈ selected T (i+d) (g i)) :
    Admissible T.N (marks (i+d) w) := by
  have a (i : ℕ) (w : Word) : 0 ≤ flag T.N (switch i false) (marks (i+d) w) := by
    unfold flag; split <;> simp
  have b := single_le_sum (f:=fun i => tally T (i+d) (g i) (flag T.N (switch i false)))
    (fun i _ => sum_nonneg (fun w _ => a i w)) u
  have p := (single_le_sum (f:=fun w => flag T.N (switch i false) (marks (i+d) w))
    (fun w _ => a i w) t).trans (b.trans_eq e)
  by_contra h
  norm_num [flag,h] at p

set_option maxHeartbeats 1600000 in
theorem flag_agrees (T : Sample) (s : α ≤ 1/1000000) : Agrees T α (flag T.N) 0 := by
  intro k A g
  exact ite_eq_left (visits_admissible s g)

set_option maxHeartbeats 1600000 in
theorem small_row (x : w ∈ words T.P r) (y : Desc r (logs T.N w))
    (g : guard r α (logs T.N w)) : exponent T.N (marks r w) ≤ 0.598 := by
  have t := ((test_guard x y).mpr g).2.2
  linarith only [t,rp]

set_option maxHeartbeats 1600000 in
theorem regular_prime (v : T.ξ ≤ η) (s : α ≤ 1/1000000)
    (h : i ∈ range (Sample.depth T.ξ)) : Regular T (i+3) (picks i α) := by
  refine ⟨fun _ p => triple_desc p.1,?_,?_⟩
  · intro w r
    obtain ⟨x,u,g⟩ := mem_filter.mp r
    exact small_row x (triple_desc u) g
  have a := (flag_agrees T s).prime v
  rw [prime_total _ _ v,prime_total _ _ v] at a
  have c : ∑ i ∈ range (Sample.depth T.ξ),
      tally T (i+3) (picks i α) ((0:Signal) (switch i false)) = 0 := by simp [tally]
  exact fun _ r => flag_sum (g:=fun i => picks i α) (a.trans c) h r

set_option maxHeartbeats 1600000 in
theorem regular_square (v : T.ξ ≤ η) (s : α ≤ 1/1000000) (m : y ≤ Adapt.mu)
    (h : i ∈ range (Sample.depth T.ξ)) : Regular T (i+1) (companions i y α) := by
  refine ⟨fun _ p => single_desc p.1,?_,?_⟩
  · intro w r
    obtain ⟨x,u,g⟩ := mem_filter.mp r
    exact small_row x (single_desc u) g
  have a := (flag_agrees T s).square v m
  rw [square_total _ _ v m,square_total _ _ v m] at a
  have c : ∑ i ∈ range (Sample.depth T.ξ),
      tally T (i+1) (companions i y α) ((0:Signal) (switch i false)) = 0 := by simp [tally]
  exact fun _ r => flag_sum (g:=fun i => companions i y α) (a.trans c) h r

end
end R124.Paper.Narrow.Placement
end

-- R124Port.PathsBin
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
variable {U₀ : Finset Word} {I₀ I₁ I₂ : Point}

set_option maxHeartbeats 1600000 in
def gran (r : ℕ) := 2000000*(r+1)
set_option maxHeartbeats 1600000 in
abbrev Color (r : ℕ) := Fin r → Fin (gran r+1)

set_option maxHeartbeats 1600000 in
def code (N r p : ℕ) : Fin (gran r + 1) :=
  Fin.ofNat _ ⌊(gran r:ℝ) * loc N p⌋₊
set_option maxHeartbeats 1600000 in
def color (N r : ℕ) (w : Word) : Color r := fun i => code N r (w i)
set_option maxHeartbeats 1600000 in
def group (T : Sample) (r : ℕ) (ϕ : StreamR → Prop) (b : Color r) :=
  (selected T r ϕ).filter (fun w => color T.N r w = b)

variable {χ : Color r}

set_option maxHeartbeats 1600000 in
theorem code_val (r : ℕ) (h : p ∈ T.P) :
    (code T.N r p).val = ⌊(gran r:ℝ) * loc T.N p⌋₊ := by
  have l : loc T.N p ≤ 1 := (loc_edge h).2.trans (by norm_num [Plan.edge])
  have e : ⌊(gran r:ℝ)*loc T.N p⌋₊ ≤ gran r := by
    exact Nat.floor_le_of_le (mul_le_of_le_one_right (by positivity) l)
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le e)

set_option maxHeartbeats 1600000 in
theorem code_close (h : p ∈ T.P) (g : q ∈ T.P) (e : code T.N r p = code T.N r q) :
    |loc T.N p-loc T.N q| ≤ 1/(gran r:ℝ) := by
  have a : ((gran r):ℝ) > 0 := by unfold gran;positivity
  have v := congrArg Fin.val e
  rw [code_val r h,code_val r g] at v
  have i := Nat.floor_le (mul_nonneg a.le (loc_edge h).1.le)
  have j := Nat.floor_le (mul_nonneg a.le (loc_edge g).1.le)
  have t := Nat.lt_floor_add_one ((gran r:ℝ) * loc T.N p)
  have u := Nat.lt_floor_add_one ((gran r:ℝ) * loc T.N q)
  rw [v] at i t
  rw [le_div_iff₀ a,←abs_of_pos a,←abs_mul,abs_le]
  constructor <;> linarith only [i,j,t,u]

set_option maxHeartbeats 1600000 in
theorem Regular.sorted (h : Regular T r ϕ) (b : w ∈ group T r ϕ χ) :
    StrictAntiOn w ↑(range r) := by
  obtain ⟨y,p⟩ := mem_filter.mp (mem_filter.mp b).1
  exact descent y (h.order _ p)

set_option maxHeartbeats 1600000 in
theorem present (h : w ∈ group T r ϕ χ) : w ∈ words T.P r :=
  (mem_filter.mp (mem_filter.mp h).1).1

set_option maxHeartbeats 1600000 in
theorem around (h : w ∈ group T r ϕ χ) (y : i ∈ range r) :
    w i ∈ T.P := (words_mem.mp (present h)).1 i (mem_range.mp y)

set_option maxHeartbeats 1600000 in
theorem equal_color (h : w ∈ group T r ϕ χ) (g : b ∈ group T r ϕ χ) (y : i ∈ range r) :
    code T.N r (w i) = code T.N r (b i) :=
  congrFun ((mem_filter.mp h).2.trans (mem_filter.mp g).2.symm) ⟨i,mem_range.mp y⟩

set_option maxHeartbeats 1600000 in
theorem Regular.narrow (h : Regular T r ϕ)
    (s : I ⊆ range r) (u : w ∈ group T r ϕ χ) (v : b ∈ group T r ϕ χ) :
    |exponent T.N (I.image w) - exponent T.N (I.image b)| ≤ 0.0000005 := by
  have t := ((h.sorted u).injOn.mono (show (↑I : Set ℕ) ⊆ ↑(range r) from s))
  have y := ((h.sorted v).injOn.mono (show (↑I : Set ℕ) ⊆ ↑(range r) from s))
  rw [exponent,exponent,sum_image t,sum_image y,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (1/(gran r:ℝ))
    (fun i x => code_close (around u (s x)) (around v (s x)) (equal_color u v (s x)))).trans ?_)
  have l : (#I:ℝ) ≤ r := by exact_mod_cast (card_le_card s).trans_eq (card_range r)
  rw [nsmul_eq_mul,←mul_div_assoc,div_le_iff₀ (by unfold gran;positivity)]
  simp only [gran,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  linarith

end
end R124.Paper.Narrow.Placement
end

-- R124Port.PathsSplit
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
variable {U₀ : Finset Word} {I₀ I₁ I₂ : Point}

variable {χ : Color r}

set_option maxHeartbeats 1600000 in
theorem Parts.first (h : Parts A B C K) : B ⊆ A := by
  rw [h.union];exact fun _ b => mem_union_left _ (mem_union_left _ b)
set_option maxHeartbeats 1600000 in
theorem Parts.second (h : Parts A B C K) : C ⊆ A := by
  rw [h.union];exact fun _ b => mem_union_left _ (mem_union_right _ b)
set_option maxHeartbeats 1600000 in
theorem Parts.third (h : Parts A B C K) : K ⊆ A := by
  rw [h.union];exact subset_union_right

set_option maxHeartbeats 1600000 in
theorem Parts.positions (h : Parts (marks r w) B C K) :
    ∃ I J S, Parts (range r) I J S ∧ I.image w = B ∧ J.image w = C ∧ S.image w = K := by
  let cut (A : Point) := (range r).filter fun i => w i ∈ A
  have v {X : Point} (u : X ⊆ marks r w) : (cut X).image w = X := by
    ext y
    simp only [cut,mem_image,mem_filter]
    constructor
    · rintro ⟨i,⟨_,t⟩,rfl⟩;exact t
    intro a
    obtain ⟨i,t,rfl⟩ := mem_image.mp (u a)
    exact ⟨i,⟨t,a⟩,rfl⟩
  refine ⟨cut B,cut C,cut K,⟨?_,?_,?_⟩,v h.first,v h.second,v h.third⟩
  · ext i
    simp only [cut,mem_union,mem_filter]
    have c : i ∈ range r → (w i ∈ B ∨ w i ∈ C) ∨ w i ∈ K := by
      intro p
      have b : w i ∈ marks r w := mem_image_of_mem _ p
      rwa [h.union,mem_union,mem_union] at b
    tauto
  · exact disjoint_left.mpr fun i x y => disjoint_left.mp h.bc (mem_filter.mp x).2 (mem_filter.mp y).2
  refine disjoint_left.mpr fun i x y => disjoint_left.mp h.last ?_ (mem_filter.mp y).2
  rcases mem_union.mp x with l|l
  · exact mem_union_left _ (mem_filter.mp l).2
  exact mem_union_right _ (mem_filter.mp l).2

set_option maxHeartbeats 1600000 in
theorem Parts.pack (h : Parts (range r) I J S) (u : StrictAntiOn w ↑(range r)) :
    Parts (marks r w) (I.image w) (J.image w) (S.image w) := by
  have v {U V : Point} (p : U ⊆ range r) (q : V ⊆ range r) (d : Disjoint U V) :
      Disjoint (U.image w) (V.image w) := by
    refine disjoint_left.mpr fun t a b => ?_
    obtain ⟨i,i₁,rfl⟩ := mem_image.mp a
    obtain ⟨j,j₁,e⟩ := mem_image.mp b
    exact disjoint_left.mp d i₁ (u.injOn (q j₁) (p i₁) e ▸ j₁)
  refine ⟨by rw [marks,h.union,image_union,image_union],v h.first h.second h.bc,?_⟩
  rw [←image_union]
  exact v (union_subset h.first h.second) h.third h.last

set_option maxHeartbeats 1600000 in
theorem eq_sorted {I : Point} (u : StrictAntiOn w ↑I) (v : StrictAntiOn b ↑I)
    (e : I.image w = I.image b) : Set.EqOn w b ↑I := by
  have c {i : ℕ} (h : i ∈ I) : w i = b i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have x : w i ∈ I.image b := e ▸ mem_image_of_mem w h
      have y : b i ∈ I.image w := e.symm ▸ mem_image_of_mem b h
      obtain ⟨j,g,t⟩ := mem_image.mp x
      obtain ⟨k,l,f⟩ := mem_image.mp y
      have a : i ≤ j := by
        by_contra! z
        exact (u g h z).ne' ((ih j z g).trans t)
      have a' : i ≤ k := by
        by_contra! z
        exact (v l h z).ne' ((ih k z l).symm.trans f)
      exact le_antisymm (t ▸ v.antitoneOn h g a) (f ▸ u.antitoneOn h l a')
  exact fun _ h => c h

set_option maxHeartbeats 1600000 in
def proj (V : Finset Word) (I : Point) := V.image fun w => I.image w
set_option maxHeartbeats 1600000 in
def get (V : Finset Word) (I A : Point) : Word :=
  if h : A ∈ proj V I then (mem_image.mp h).choose else 0

set_option maxHeartbeats 1600000 in
theorem get_spec (t : A ∈ proj U₀ I) : get U₀ I A ∈ U₀ ∧ I.image (get U₀ I A) = A := by
  rw [get,dite_eq_left t]
  exact (mem_image.mp t).choose_spec

set_option maxHeartbeats 1600000 in
theorem Regular.recover (h : Regular T r ϕ) (s : I ⊆ range r)
    (v : w ∈ group T r ϕ χ) :
    Set.EqOn (get (group T r ϕ χ) I (I.image w)) w ↑I := by
  obtain ⟨t,y⟩ := get_spec (show I.image w ∈ proj (group T r ϕ χ) I from
    mem_image_of_mem (fun w => I.image w) v)
  exact eq_sorted ((h.sorted t).mono s) ((h.sorted v).mono s) y

end
end R124.Paper.Narrow.Placement
end

-- R124Port.PathsJoin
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
variable {U₀ : Finset Word} {I₀ I₁ I₂ : Point}
variable {χ : Color r} {A₀ A₁ A₂ : Point}

set_option maxHeartbeats 1600000 in
def fuse (V : Finset Word) (I J S A B C : Point) : Word := fun i =>
  if i ∈ I then get V I A i else if i ∈ J then get V J B i else
  if i ∈ S then get V S C i else 0

set_option maxHeartbeats 1600000 in
def joint (V : Finset Word) (I J S : Point) :=
  (proj V I) ×ˢ (proj V J) ×ˢ (proj V S)

set_option maxHeartbeats 1600000 in
abbrev Trio := Point × Point × Point
variable {t₀ : Trio}

set_option maxHeartbeats 1600000 in
def unpack (V : Finset Word) (I J S : Point) (t : Trio) := fuse V I J S t.1 t.2.1 t.2.2
set_option maxHeartbeats 1600000 in
def project (I J S : Point) (w : Word) : Trio := (I.image w,J.image w,S.image w)

set_option maxHeartbeats 1600000 in
theorem project_mem (I J S : Point) (h : w ∈ U₀) : project I J S w ∈ joint U₀ I J S :=
  mem_product.mpr ⟨mem_image_of_mem (fun w => I.image w) h,mem_product.mpr
    ⟨mem_image_of_mem (fun w => J.image w) h,mem_image_of_mem (fun w => S.image w) h⟩⟩

set_option maxHeartbeats 1600000 in
theorem Parts.undo (h : Parts (range r) I J S) (v : t₀ ∈ joint U₀ I J S) :
    project I J S (unpack U₀ I J S t₀) = t₀ := by
  obtain ⟨e,f⟩ := mem_product.mp v
  obtain ⟨g,k⟩ := mem_product.mp f
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [project,unpack]
  · refine (image_congr (s:=I) ?_).trans (get_spec e).2
    exact fun i y => by change i ∈ I at y;simp [fuse,y]
  · refine (image_congr (s:=J) ?_).trans (get_spec g).2
    intro i y
    have t : i ∉ I := fun b => disjoint_left.mp h.bc b y
    change i ∈ J at y
    simp [fuse,t,y]
  · refine (image_congr (s:=S) ?_).trans (get_spec k).2
    intro i y
    have t : i ∉ I := fun b => disjoint_left.mp h.last (mem_union_left _ b) y
    have u : i ∉ J := fun b => disjoint_left.mp h.last (mem_union_right _ b) y
    change i ∈ S at y
    simp [fuse,t,u,y]

set_option maxHeartbeats 1600000 in
theorem Parts.outside (h : Parts (range r) I J S) (v : r ≤ i) :
    unpack U₀ I J S t₀ i = 0 := by
  have n : i ∉ range r := by simpa using v
  simp only [h.union,mem_union,not_or] at n
  simp [unpack,fuse,n]

set_option maxHeartbeats 1600000 in
theorem Regular.undo (h : Regular T r ϕ) (d : Parts (range r) I J S)
    (v : w ∈ group T r ϕ χ) :
    unpack (group T r ϕ χ) I J S (project I J S w) = w := by
  funext i
  by_cases t : i ∈ range r
  · unfold unpack project fuse
    split
    · exact h.recover d.first v ‹_›
    split
    · exact h.recover d.second v ‹_›
    split
    · exact h.recover d.third v ‹_›
    rw [d.union,mem_union,mem_union] at t
    tauto
  rw [d.outside (not_lt.mp (mt mem_range.mpr t)),(words_mem.mp (present v)).2 i
    (not_lt.mp (mt mem_range.mpr t))]

set_option maxHeartbeats 1600000 in
theorem Parts.borrow (h : Parts (range r) I J S) (v : t₀ ∈ joint U₀ I J S) (y : i ∈ range r) :
    ∃ w ∈ U₀, unpack U₀ I J S t₀ i = w i := by
  obtain ⟨e,f⟩ := mem_product.mp v
  obtain ⟨g,k⟩ := mem_product.mp f
  unfold unpack fuse
  split
  · exact ⟨_,(get_spec e).1,rfl⟩
  split
  · exact ⟨_,(get_spec g).1,rfl⟩
  split
  · exact ⟨_,(get_spec k).1,rfl⟩
  rw [h.union,mem_union,mem_union] at y
  tauto

set_option maxHeartbeats 1600000 in
theorem Parts.restore (h : Parts (range r) I J S)
    (v : t₀ ∈ joint (group T r ϕ χ) I J S)
    (t : ϕ (logs T.N (unpack (group T r ϕ χ) I J S t₀))) :
    unpack (group T r ϕ χ) I J S t₀ ∈ group T r ϕ χ := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨words_mem.mpr ⟨?_,fun _ u => h.outside u⟩,t⟩,?_⟩
  · intro i y
    obtain ⟨w,g,b⟩ := h.borrow v (mem_range.mpr y)
    exact b.symm ▸ around g (mem_range.mpr y)
  funext i
  obtain ⟨w,g,b⟩ := h.borrow v (mem_range.mpr i.isLt)
  exact (congrArg (code T.N r) b).trans (congrFun (mem_filter.mp g).2 i)

end
end R124.Paper.Narrow.Placement
end

-- R124Port.PathsCoords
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
variable {U₀ : Finset Word} {I₀ I₁ I₂ : Point}
variable {χ : Color r} {A₀ A₁ A₂ : Point}

set_option maxHeartbeats 1600000 in
def denomL (N : ℕ) := Plan.scale*Real.log N

set_option maxHeartbeats 1600000 in
theorem denomL_pos (T : Sample) : 0 < denomL T.N :=
  mul_pos Plan.scale_pos (Real.log_pos (by exact_mod_cast T.sample.big))

set_option maxHeartbeats 1600000 in
theorem log_low (t : p ∈ T.P) : Low T.N (Real.log p) := by
  have h := T.eligible.mp t
  have v := (loc_le T.sample.big h.1 Adapt.mu).mp h.2.2.2
  have p₀ : 1 ≤ (T.N:ℝ) := by exact_mod_cast T.sample.big.le
  have b := v.trans (Real.rpow_le_rpow_of_exponent_le p₀
    (by norm_num [Plan.scale,Adapt.mu] : Plan.scale*Adapt.mu ≤ 1))
  rw [Real.rpow_one] at b
  exact Low.one h.1.pos (Nat.cast_le.mp b)

set_option maxHeartbeats 1600000 in
theorem coord_log (T : Sample) (p : ℕ) : (1:ℝ)*denomL T.N*loc T.N p = Real.log p := by
  rw [one_mul]
  exact mul_div_cancel₀ (Real.log p) (denomL_pos T).ne'

set_option maxHeartbeats 1600000 in
theorem get_low (s : I ⊆ range r) (m : A ∈ proj (group T r ϕ χ) I) (b : i ∈ I) :
    Low (T.N^1) (Real.log (get (group T r ϕ χ) I A i)) := by
  rw [pow_one]
  exact log_low (around (get_spec m).1 (s b))

set_option maxHeartbeats 1600000 in
theorem Parts.coords (h : Parts (range r) I J S) (T : Sample) (ϕ : StreamR → Prop) (χ : Color r) :
    let V := group T r ϕ χ
    Coordinates T.N (proj V I) (proj V J) (proj V S) (denomL T.N)
      (fun A B C => logs T.N (fuse V I J S A B C)) := by
  intro V i
  have z : Low (T.N^1) 0 := Low.zero (by rw [pow_one];exact T.sample.big.le)
  by_cases a : i ∈ I
  · refine ⟨fun A => Real.log (get V I A i),fun _ => 0,fun _ => 0,0,fun _ m =>
      get_low h.first m a,fun _ _ => z,fun _ _ => z,?_⟩
    intro A _ B _ C _
    simpa only [logs,fuse,a,ite_true,Nat.cast_one,add_zero] using coord_log T (get V I A i)
  by_cases b : i ∈ J
  · refine ⟨fun _ => 0,fun B => Real.log (get V J B i),fun _ => 0,0,fun _ _ => z,fun _ m =>
      get_low h.second m b,fun _ _ => z,?_⟩
    intro A _ B _ C _
    simpa only [logs,fuse,a,b,ite_false,ite_true,Nat.cast_one,zero_add,add_zero] using
      coord_log T (get V J B i)
  by_cases y : i ∈ S
  · refine ⟨fun _ => 0,fun _ => 0,fun C => Real.log (get V S C i),0,fun _ _ => z,fun _ _ => z,
      fun _ m => get_low h.third m y,?_⟩
    intro A _ B _ C _
    simpa only [logs,fuse,a,b,y,ite_false,ite_true,Nat.cast_one,zero_add,add_zero] using
      coord_log T (get V S C i)
  refine ⟨fun _ => 0,fun _ => 0,fun _ => 0,0,fun _ _ => z,fun _ _ => z,fun _ _ => z,?_⟩
  intro A _ B _ C _
  simp [logs,fuse,a,b,y,loc]

set_option maxHeartbeats 1600000 in
theorem Regular.cap (h : Regular T r ϕ) (s : I ⊆ range r)
    (u : w ∈ group T r ϕ χ) : exponent T.N (I.image w) ≤ 0.61 := by
  have a : I.image w ⊆ marks r w := Finset.image_mono _ s
  have b := marks_sub (present u)
  have t := sum_le_sum_of_subset_of_nonneg (f:=loc T.N) a
    (fun i y _ => (loc_edge (b y)).1.le)
  exact t.trans ((h.size w (mem_filter.mp u).1).trans (by norm_num))

set_option maxHeartbeats 1600000 in
theorem Regular.region (h : Regular T r ϕ) (s : I ⊆ range r)
    (u : w ∈ group T r ϕ χ) (m : a.natAbs = T.d) :
    Region T.N a T.ξ (proj (group T r ϕ χ) I) (exponent T.N (I.image w)) := by
  refine ⟨?_,?_,h.cap s u⟩
  · intro A y
    obtain ⟨b,t,rfl⟩ := mem_image.mp y
    rw [m]
    exact Subset.trans (Finset.image_mono _ s) (marks_sub (present t))
  intro A y
  obtain ⟨b,t,rfl⟩ := mem_image.mp y
  exact h.narrow s t u

end
end R124.Paper.Narrow.Placement
end

-- R124Port.PathsExact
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
variable {U₀ : Finset Word} {I₀ I₁ I₂ : Point}
variable {χ : Color r} {A₀ A₁ A₂ : Point}

set_option maxHeartbeats 1600000 in
def rejoined (T : Sample) (r : ℕ) (ϕ : StreamR → Prop) (χ : Color r) (I J S : Point) :=
  fun (t : Trio) => ϕ (logs T.N (unpack (group T r ϕ χ) I J S t))

set_option maxHeartbeats 1600000 in
theorem Regular.fiber (h : Regular T r ϕ) (d : Parts (range r) I J S) (χ : Color r) :
    (group T r ϕ χ).image (project I J S) =
      (joint (group T r ϕ χ) I J S).filter (rejoined T r ϕ χ I J S) := by
  ext t
  constructor
  · intro x
    obtain ⟨w,y,rfl⟩ := mem_image.mp x
    refine mem_filter.mpr ⟨project_mem _ _ _ y,?_⟩
    unfold rejoined
    rw [h.undo d y]
    exact (mem_filter.mp (mem_filter.mp y).1).2
  intro x
  obtain ⟨v,t₁⟩ := mem_filter.mp x
  exact mem_image.mpr ⟨_,d.restore v t₁,d.undo v⟩

set_option maxHeartbeats 1600000 in
def oneW : Tensor.Weight := fun _ => 1

set_option maxHeartbeats 1600000 in
theorem one_ball (Y : Finset Point) : Ball Y oneW := fun _ _ => by simp [oneW]

set_option maxHeartbeats 1600000 in
def masked (T : Sample) (r : ℕ) (ϕ : StreamR → Prop) (χ : Color r) (I J S : Point) :=
  fun A B C => ϕ (logs T.N (fuse (group T r ϕ χ) I J S A B C))

set_option maxHeartbeats 1600000 in
theorem Regular.formula (h : Regular T r ϕ) (d : Parts (range r) I J S) (χ : Color r)
    (E : ℕ → ℂ) :
    let V := group T r ϕ χ
    ∑ w ∈ V, E (Euler.pack (marks r w)) =
      Tensor.test (proj V I) (proj V J) (proj V S) oneW oneW oneW
        (Tensor.mask (masked T r ϕ χ I J S) (raw E)) := by
  intro V
  let f : Trio → ℂ := fun t => raw E t.1 t.2.1 t.2.2
  have t : Set.InjOn (project I J S) ↑V := by
    intro b x w y z
    exact (h.undo d x).symm.trans ((congrArg (unpack V I J S) z).trans (h.undo d y))
  calc
    _ = ∑ t ∈ V.image (project I J S), f t := by
      rw [sum_image t]
      refine sum_congr rfl (fun w v => ?_)
      rw [(d.pack (h.sorted v)).prod]
      rfl
    _ = _ := by
      unfold V
      rw [h.fiber d,joint,sum_filter,sum_product]
      simp only [sum_product,Tensor.test,oneW,one_mul]
      rfl

set_option maxHeartbeats 1600000 in
theorem Regular.bound (h : Regular T r ϕ) (m : a.natAbs = T.d)
    (z : Plan.Ambient lam n) (t : Three T.N a T.ξ lam n E e)
    (u : 0 ≤ e) (χ : Color r) (b : ℝ) (b₀ : 0 ≤ b)
    (x : ∀ I J S, Parts (range r) I J S →
      let V := group T r ϕ χ
      Operator (proj V I) (proj V J) (proj V S) (masked T r ϕ χ I J S) b) :
    ‖∑ w ∈ group T r ϕ χ, E (Euler.pack (marks r w))‖ ≤ b*e := by
  by_cases y : (group T r ϕ χ).Nonempty
  · obtain ⟨w,g⟩ := y
    obtain ⟨B,C,K,q,_,safe⟩ := h.ready w (mem_filter.mp g).1 lam n z
    obtain ⟨I,J,S,d,rfl,rfl,rfl⟩ := q.positions
    rw [h.formula d]
    have y := t _ _ _ _ _ _ (h.region d.first g m) (h.region d.second g m)
      (h.region d.third g m) safe
    exact x _ _ _ d u y _ _ _ (one_ball _) (one_ball _) (one_ball _)
  rw [not_nonempty_iff_eq_empty.mp y,sum_empty,norm_zero]
  exact mul_nonneg b₀ u

end
end R124.Paper.Narrow.Placement
end

-- R124Port.PathsResult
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
variable {U₀ : Finset Word} {I₀ I₁ I₂ : Point}
variable {χ : Color r} {A₀ A₁ A₂ : Point}

set_option maxHeartbeats 1600000 in
def total (T : Sample) (r : ℕ) (ϕ : StreamR → Prop) (E : ℕ → ℂ) :=
  ∑ w ∈ selected T r ϕ, E (Euler.pack (marks r w))

set_option maxHeartbeats 1600000 in
def testBound (r : ℕ) (ϕ : StreamR → Prop) (d : ℕ) :=
  ∀ (T : Sample), Regular T r ϕ → ∀ (a : ℤ), a.natAbs = T.d →
    ∀ lam n, Plan.Ambient lam n → ∀ (E : ℕ → ℂ) (e : ℝ), 0 ≤ e →
    Three T.N a T.ξ lam n E e →
      ‖total T r ϕ E‖ ≤ ((Fintype.card (Color r):ℝ) * Tensor.loss T.N ^ d) * e

set_option maxHeartbeats 1600000 in
theorem test_bound (r : ℕ) (p : Tame ϕ) : ∃ d, testBound r ϕ d := by
  obtain ⟨d,b⟩ := p
  refine ⟨d,?_⟩
  intro T g a l lam n z E e h t
  have y : 0 < T.N := by exact Nat.zero_lt_of_lt T.sample.big
  have w : 0 ≤ Tensor.loss T.N := le_trans (by norm_num) (Tensor.loss_min y)
  have s (χ : Color r) :
      ‖∑ u ∈ group T r ϕ χ, E (Euler.pack (marks r u))‖ ≤ Tensor.loss T.N^d*e :=
    g.bound l z t h χ _ (pow_nonneg w d)
      (fun I J S r' => b y (denomL_pos T) (r'.coords T ϕ χ))
  rw [total,← sum_fiberwise (selected T r ϕ) (color T.N r)]
  exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun χ _ => s χ)).trans_eq
    (by rw [nsmul_eq_mul,card_univ,mul_assoc]))

set_option maxHeartbeats 1600000 in
theorem prime_test (α : ℝ) (i : ℕ) : ∃ d, testBound (i+3) (picks i α) d :=
  test_bound _ ((triple_tame i).and (guard_tame _ α))

set_option maxHeartbeats 1600000 in
theorem companion_test (α y : ℝ) (i : ℕ) : ∃ d, testBound (i+1) (companions i y α) d :=
  test_bound _ ((single_tame i y).and (guard_tame _ α))

set_option maxHeartbeats 1600000 in
def applyFee (a : Row N) (α ξ : ℝ) (w : Point → ℝ) (k : Bool) (E : ℕ → ℂ) :=
  fee (Lcm.pool (table a ξ) (Density.scale N α))
    (Lcm.row (table a ξ) (Density.scale N α) w k (tail (ξ/α))) E

set_option maxHeartbeats 1600000 in
theorem true_tally (s : Test N) (α ξ : ℝ) (w : Point → ℝ) (k : Bool)
    (T : Sample) (r : ℕ) (ϕ : StreamR → Prop) :
    (tally T r ϕ (driven s.a α ξ w (compDelta s) k):ℂ) =
      total T r ϕ (applyFee s.a α ξ w k (fun n => (s.delta n:ℂ))) := by
  rw [tally,total,Complex.ofReal_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [driven,Lcm.expand,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,applyFee,fee,compDelta]

end
end R124.Paper.Narrow.Placement
end

-- R124Port.PathsSavings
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
variable {U₀ : Finset Word} {I₀ I₁ I₂ : Point}
variable {χ : Color r} {A₀ A₁ A₂ : Point}

set_option maxHeartbeats 1600000 in
theorem expense {C : ℝ} (u : 0 ≤ C) (p d : ℕ) :
    ∀ᶠ j : ℕ in atTop, let H := (2^j:ℕ)
      ∀ N, Close N H →
      C * Tensor.loss N^d * (64*((j:ℝ)+1)^3*((H:ℝ)/Real.log H^(p+d+4))) ≤
       (H:ℝ)/Real.log H^p := by
  have y := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ)<2))
  filter_upwards [y.eventually_ge_atTop 100,y.eventually_ge_atTop (C*64*3^(d+3))]
    with j e v H N t
  change 100 ≤ Real.log H at e
  change C*64*3^(d+3) ≤ Real.log H at v
  have hp := t.pos
  have n : 0 < N := Nat.zero_lt_of_lt t.big
  have l : 0 ≤ Tensor.loss N := le_trans (by norm_num) (Tensor.loss_min n)
  have a : Tensor.loss N ≤ 3*Real.log H := by unfold Tensor.loss;linarith only [t.hi,e]
  have b : (j:ℝ)+1 ≤ 3*Real.log H := by
    have r : Real.log H = (j:ℝ)*Real.log 2 := by rw [show H = 2^j from rfl,Nat.cast_pow,
      Nat.cast_ofNat,Real.log_pow]
    have f := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) j)
    linarith only [r,e,f]
  have w := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l a d) u)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) b 3) (by norm_num : (0:ℝ) ≤ 64))
      (show 0 ≤ (H:ℝ)/Real.log H^(p+d+4) by positivity)) (by positivity) (by positivity)
  refine w.trans ?_
  rw [show p+d+4=p+(d+3)+1 by omega,pow_succ,pow_add]
  have r := mul_le_mul_of_nonneg_right v (show 0 ≤ (H:ℝ) by positivity)
  field_simp
  convert mul_le_mul_of_nonneg_right r (show 0 ≤ Real.log H^2*Real.log H^d*Real.log H^p by positivity) using 1 <;> ring

set_option maxHeartbeats 1600000 in
theorem path_saving (hg : PrimitiveGRH) (p i r : ℕ) (v : Tame ϕ) (x : 0 < ξ) :
    ∀ᶠ j : ℕ in atTop, let H := (2^j:ℕ)
      ∀ T : Sample, T.ξ = ξ → Close T.N H → Regular T r ϕ →
      ∀ a : ℤ, a ≠ 0 → a.natAbs = T.d → a.natAbs ≤ T.N →
      ∀ M U, H ≤ 10000000*M*U → M*U ≤ H → 0 < U →
      0.003 ≤ r6Log H U → r6Log H U ≤ 0.334 →
      ∀ c β γ, Moving.Cluster M β → Moving.Short H U W c i a γ →
      (∀ m n, β m ≠ 0 → γ n ≠ 0 → m*n < H) →
      ∀ V δ, Cover T.N T.d T.ξ V δ →
      ‖total T r ϕ (fee V δ (Moving.sumError M U a β γ))‖ ≤ (H:ℝ)/Real.log H^p := by
  obtain ⟨d,g⟩ := test_bound r v
  filter_upwards [all_media hg (p+d+4) i x,
    expense (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Color r))) p d]
    with j t k H T tx u b a y m w M U n v s l h c β γ bc gc t' V δ z
  have r₀ : 0 < Real.log H := u.pos
  refine (g T b a m _ _ (u.ambient l h) _ (64*((j:ℝ)+1)^3*((H:ℝ)/Real.log H^(p+d+4))) ?_ ?_).trans (k T.N u)
  · positivity
  rw [tx] at z ⊢
  exact t T.N u a y w M U n v s l h c β γ bc gc t' V δ (by rwa [m])

end
end R124.Paper.Narrow.Placement
end

-- R124Port.RayBeam
section
namespace R124.Paper.Ray
open Finset Filter Dispersion Narrow Narrow.Placement
open Bad (tau tau_nn tau_ge tau_mono distance phi_loss)
open Sift.Cube Local
open scoped Topology Classical
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U : ℕ} {a : ℤ} {A B t x y e ξ : ℝ}
variable {I J : Finset ℕ} {K F G E : ℕ → ℂ} {f g w : ℕ → ℝ}
variable {T : Narrow.Sample} {V : Finset Point} {δ : Point → ℝ} {ϕ : StreamR → Prop}

set_option maxHeartbeats 1350000 in
def cap (N : ℕ) := ⌊(N:ℝ)^(3/5:ℝ)⌋₊

set_option maxHeartbeats 1350000 in
theorem cap_pos (p : 0 < N) : 0 < cap N := Nat.le_floor
  (by rw [Nat.cast_one];exact Real.one_le_rpow (by exact_mod_cast p) (by norm_num))

set_option maxHeartbeats 1350000 in
theorem cap_le (N : ℕ) : (cap N:ℝ) ≤ (N:ℝ)^(3/5:ℝ) := Nat.floor_le (by positivity)

set_option maxHeartbeats 1350000 in
theorem cap_top (p : 0 < N) : cap N ≤ N := Nat.cast_le (α:=ℝ) |>.mp
  ((cap_le N).trans (Real.rpow_le_self_of_one_le (by exact_mod_cast p) (by norm_num)))

set_option maxHeartbeats 1350000 in
structure Beam (N : ℕ) (a : ℤ) where
  op : (ℕ → ℂ) →ₗ[ℂ] ℂ
  bound : ∀ (E : ℕ → ℂ) (f : ℕ → ℝ),
    (∀ q ∈ box (cap N), 0 ≤ f q) →
    (∀ q ∈ box (cap N), W.Coprime q → a.natAbs.Coprime q → ‖E q‖ ≤ f q) →
    ‖op E‖ ≤ 8 * ∑ q ∈ box (cap N), tau q^2 * f q

set_option maxHeartbeats 1350000 in
def value (T : Narrow.Sample) (r : ℕ) (ϕ : StreamR → Prop)
    (V : Finset Point) (δ : Point → ℝ) : (ℕ → ℂ) →ₗ[ℂ] ℂ where
  toFun E := total T r ϕ (fee V δ E)
  map_add' x y := by simp only [total,fee,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c x := by
    simp only [total,fee,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 1350000 in
def key (r : ℕ) (x : Word × Point) := Placement.first (marks r x.1,x.2)

set_option maxHeartbeats 1350000 in
theorem bounds (h : Regular T r ϕ) (v : Cover T.N T.d T.ξ V δ)
    (t : Word × Point) (p : t ∈ Placement.selected T r ϕ ×ˢ V) :
    key r t ∈ box (cap T.N) ∧ W.Coprime (key r t) ∧ T.d.Coprime (key r t) ∧
    |δ t.2| ≤ 8 * tau (key r t)^2 := by
  obtain ⟨y,g⟩ := mem_product.mp p
  have b := marks_sub (mem_filter.mp y).1
  obtain ⟨z,d⟩ := v.fees _ g
  have k := Nat.mul_pos (T.sound.sub b).pos (small_prime T.sample.big z).1.pos
  obtain ⟨m,n⟩ := first_units T.sample.big b z
  refine ⟨mem_Icc.mpr ⟨k,Nat.le_floor ?_⟩,m,n,d.trans ?_⟩
  · have w : (1:ℝ) ≤ T.N := by exact_mod_cast T.sample.big.le
    rw [key,Placement.first,Nat.cast_mul,←Narrow.Companion.pow_exponent b]
    refine (mul_le_mul_of_nonneg_left (v.low _ g) (by positivity)).trans ?_
    rw [← Real.rpow_add (by linarith : (0:ℝ)<T.N)]
    refine Real.rpow_le_rpow_of_exponent_le w ?_
    unfold Plan.scale
    linarith only [h.size _ y]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tau_nn _)
    (tau_mono (dvd_mul_left _ _) k) _) (by norm_num)

set_option maxHeartbeats 1350000 in
theorem key_inj (h : Regular T r ϕ) (v : Cover T.N T.d T.ξ V δ) :
    Set.InjOn (key r) ↑(Placement.selected T r ϕ ×ˢ V) := by
  rintro ⟨x,A⟩ u ⟨y,B⟩ i e
  obtain ⟨u,f⟩ := mem_product.mp u
  obtain ⟨i,g⟩ := mem_product.mp i
  have w := (mem_filter.mp u).1
  have z := (mem_filter.mp i).1
  have a := first_inj (Y:=T.P.powerset) (ξ:=T.ξ) T.sample.big (fun _ q => mem_powerset.mp q)
    (fun G p => (v.fees G p).1)
  have y₁ : (marks r x,A) ∈ T.P.powerset ×ˢ V := mem_product.mpr ⟨mem_powerset.mpr (marks_sub w),f⟩
  have y₂ : (marks r y,B) ∈ T.P.powerset ×ˢ V := mem_product.mpr ⟨mem_powerset.mpr (marks_sub z),g⟩
  have t := Prod.mk.inj (a y₁ y₂ e)
  have s := eq_sorted (descent w (h.order _ (mem_filter.mp u).2))
    (descent z (h.order _ (mem_filter.mp i).2)) t.1
  refine Prod.ext (show x = y from ?_) t.2
  funext l
  rcases lt_or_ge l r with b|b
  · exact s (mem_range.mpr b)
  exact ((words_mem.mp w).2 _ b).trans ((words_mem.mp z).2 _ b).symm

set_option maxHeartbeats 1350000 in
def formed (h : Regular T r ϕ) (v : Cover T.N T.d T.ξ V δ) (y : a.natAbs = T.d) :
    Beam T.N a where
  op := value T r ϕ V δ
  bound := by
    intro E f p m
    let U := Placement.selected T r ϕ ×ˢ V
    let g : Word × Point → ℂ := fun t => (δ t.2:ℂ)*E (key r t)
    have eq : value T r ϕ V δ E = ∑ t ∈ U, g t := by
      rw [show U = Placement.selected T r ϕ ×ˢ V from rfl,sum_product];rfl
    rw [eq,mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum_of_injOn (key r) (key_inj h v) ?_ ?_ ?_)
    · intro q z
      obtain ⟨t,u,rfl⟩ := mem_image.mp z
      exact (bounds h v t u).1
    · intro t u
      obtain ⟨q,b,c,d⟩ := bounds h v t u
      unfold g
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,←mul_assoc]
      exact mul_le_mul d (m _ q b (y.symm ▸ c)) (norm_nonneg _) (by positivity)
    intro q z _
    exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (p _ z))

end
end R124.Paper.Ray
end

-- R124Port.RayAction
section
namespace R124.Paper.Ray
open Finset Filter Dispersion Narrow Narrow.Placement
open Bad (tau tau_nn tau_ge tau_mono distance phi_loss)
open Sift.Cube Local
open scoped Topology Classical
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U : ℕ} {a : ℤ} {A B t x y e ξ : ℝ}
variable {I J : Finset ℕ} {K F G E : ℕ → ℂ} {f g w : ℕ → ℝ}
variable {T : Narrow.Sample} {V : Finset Point} {δ : Point → ℝ} {ϕ : StreamR → Prop}
variable {R : Beam N a}

set_option maxHeartbeats 1350000 in
def diff (a : ℤ) (n q : ℕ) := Bad.discrepancy a q n 1

set_option maxHeartbeats 1350000 in
theorem diff_eq (a : ℤ) (m n q : ℕ) : diff a (m*n) q = Bad.discrepancy a q m n := by
  simp only [diff,Bad.discrepancy,Spectral.hit,Bad.uniform,Nat.cast_one,one_mul,Nat.cast_mul,
    Nat.coprime_mul_iff_left]
  rw [mul_comm (m:ℤ)]
  congr 1
  exact if_congr (and_iff_left (by simp)) rfl rfl

namespace Beam
set_option maxHeartbeats 1350000 in
def profile (R : Beam N a) (n : ℕ) := R.op (diff a n)

set_option maxHeartbeats 1350000 in
theorem apply_total {ι : Type*} (R : Beam N a) (s : Finset ι) (u : ι → ℂ) (w : ι → ℕ) :
    R.op (fun q => ∑ i ∈ s, u i * diff a (w i) q) =
      ∑ i ∈ s, u i * R.profile (w i) := by
  rw [show (fun q => ∑ i ∈ s, u i * diff a (w i) q) =
        ∑ i ∈ s, u i • diff a (w i) from by ext q;simp,map_sum]
  exact sum_congr rfl fun i _ => R.op.map_smul _ _

set_option maxHeartbeats 1350000 in
theorem apply_double {ι κ : Type*} (R : Beam N a) (s : Finset ι) (t : Finset κ)
    (u : ι → κ → ℂ) (w : ι → κ → ℕ) :
    R.op (fun q => ∑ i ∈ s, ∑ j ∈ t, u i j * diff a (w i j) q) =
      ∑ i ∈ s, ∑ j ∈ t, u i j * R.profile (w i j) := by
  have v := R.apply_total (s ×ˢ t) (fun x => u x.1 x.2) (fun x => w x.1 x.2)
  simpa only [sum_product] using v

set_option maxHeartbeats 1350000 in
theorem bilinear (R : Beam N a) (M U : ℕ) (f g : ℕ → ℝ) :
    R.op (Moving.sumError M U a f g) =
      ∑ m ∈ (Ioc M (2*M)).filter Odd, ∑ n ∈ Ioc U (2*U), (f m:ℂ)*(g n:ℂ)*R.profile (m*n) := by
  have y := R.apply_double ((Ioc M (2*M)).filter Odd) (Ioc U (2*U))
    (fun m n => (f m:ℂ)*(g n:ℂ)) (fun m n => m*n)
  simp_rw [diff_eq] at y
  exact y

set_option maxHeartbeats 1350000 in
theorem long (R : Beam N a) (u v l m e : ℕ) (g h : ℕ → ℝ) :
    R.op (fun q => Box.longSum a q e u v W W l m g h) =
      ∑ i ∈ range l, ∑ j ∈ range m, (g i:ℂ)*(h j:ℂ)*R.profile (e*(u+W*i)*(v+W*j)) := by
  have y := R.apply_double (range l) (range m) (fun i j => (g i:ℂ)*(h j:ℂ))
    (fun i j => e*(u+W*i)*(v+W*j))
  simp_rw [diff_eq,mul_assoc] at y
  simpa only [Box.longSum,mul_assoc] using y

set_option maxHeartbeats 1350000 in
def wealth (N : ℕ) := 32*∑ q ∈ box (cap N), tau q^2 * Box.budget q
set_option maxHeartbeats 1350000 in
theorem wealth_nn (N : ℕ) : 0 ≤ wealth N :=
  mul_nonneg (by norm_num) (sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (Box.budget_nn _)))

set_option maxHeartbeats 1350000 in
theorem long_bound (R : Beam N a) (u v l m e : ℕ) {h : ℕ → ℝ}
    (gn : ∀ i, 0 ≤ g i) (hn : ∀ j, 0 ≤ h j) (gp : Monotone g) (hp : Monotone h) :
    ‖∑ i ∈ range l, ∑ j ∈ range m, (g i:ℂ)*(h j:ℂ)*R.profile (e*(u+W*i)*(v+W*j))‖ ≤
      g l * h m * wealth N := by
  rw [←R.long]
  refine (R.bound _ (fun q => 4*g l*h m*Box.budget q)
    (fun _ _ => mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (gn _)) (hn _))
      (Box.budget_nn _)) ?_).trans_eq ?_
  · intro q z t j
    have : NeZero q := ⟨Nat.ne_of_gt ((mem_Icc.mp z).1)⟩
    exact Box.weighted j t t _ _ _ _ _ gn hn gp hp
  unfold wealth
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring
end Beam

end
end R124.Paper.Ray
end

-- R124Port.RayPoint
section
namespace R124.Paper.Ray
open Finset Filter Dispersion Narrow Narrow.Placement
open Bad (tau tau_nn tau_ge tau_mono distance phi_loss)
open Sift.Cube Local
open scoped Topology Classical
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U : ℕ} {a : ℤ} {A B t x y e ξ : ℝ}
variable {I J : Finset ℕ} {K F G E : ℕ → ℂ} {f g w : ℕ → ℝ}
variable {T : Narrow.Sample} {V : Finset Point} {δ : Point → ℝ} {ϕ : StreamR → Prop}
variable {R : Beam N a}

set_option maxHeartbeats 1350000 in
theorem regular_cost (p : 0 < d) (n : ℕ) :
    ‖Bad.uniform d n 1‖ ≤ tau d/d := by
  have z := Nat.totient_pos.mpr p
  have v := tau_nn d
  unfold Bad.uniform
  split
  · rw [norm_div,norm_one,Complex.norm_natCast,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul]
    exact phi_loss p
  rw [norm_zero];positivity

set_option maxHeartbeats 1350000 in
def mark (x d : ℕ) : ℝ := if d ∣ x then 1 else 0
set_option maxHeartbeats 1350000 in
theorem mark_nn (x d : ℕ) : 0 ≤ mark x d := by unfold mark;split <;> simp

set_option maxHeartbeats 1350000 in
theorem extra (a : ℤ) (n : ℕ) (p : 0 < d) :
    ‖diff a n d‖ ≤ mark (distance a n) d + tau d/d := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ (regular_cost p n))
  unfold Spectral.hit mark distance
  simp only [Nat.cast_one,one_mul,Int.natCast_dvd]
  split <;> simp

set_option maxHeartbeats 1350000 in
theorem mark_cost (p : 0 < n) (Q : ℕ) :
    ∑ d ∈ box Q, tau d^2 * mark n d ≤ tau n^3 := by
  have t : (box Q).filter (fun d => d ∣ n) ⊆ n.divisors :=
    fun _ y => Nat.mem_divisors.mpr ⟨(mem_filter.mp y).2,p.ne'⟩
  have k := sum_le_card_nsmul ((box Q).filter (fun d => d ∣ n)) (fun d => tau d^2)
    (tau n^2) (fun _ y => pow_le_pow_left₀ (tau_nn _) (tau_mono (mem_filter.mp y).2 p) 2)
  simp only [mark,mul_ite,mul_one,mul_zero,←sum_filter]
  rw [nsmul_eq_mul] at k
  rw [pow_succ',pow_two]
  rw [pow_two] at k
  exact k.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card t)) (mul_self_nonneg _))

set_option maxHeartbeats 1350000 in
theorem ht_mono (d : 0 < m) (r : m ≤ n) : ht m ≤ ht n := add_le_add le_rfl (Real.log_le_log (by positivity) (by exact_mod_cast r))

set_option maxHeartbeats 1350000 in
theorem Beam.initial (R : Beam N a) (p : 0 < N) (n : ℕ) :
    ‖R.profile n‖ ≤ 8*((∑ d ∈ box (cap N), tau d^2 * mark (distance a n) d) + ht N^8) := by
  refine (R.bound _ (fun q => mark (distance a n) q + tau q/q)
    (fun q _ => add_nonneg (mark_nn _ _) (div_nonneg (tau_nn _) (by positivity)))
    (fun q h _ _ => extra _ _ (mem_Icc.mp h).1)).trans ?_
  simp only [mul_add,sum_add_distrib]
  have v := (moment_tau (cap N) 3).trans (pow_le_pow_left₀
    (zero_le_one.trans (ht_ge _)) (ht_mono (cap_pos p) (cap_top p)) _)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) v) (by norm_num))
  exact sum_congr rfl fun q _ => by rw [harmonicWeight,pow_succ,←mul_div_assoc];rfl

set_option maxHeartbeats 1350000 in
theorem Beam.normal (R : Beam N a) (p : 0 < N) (z : (n:ℤ) ≠ a) :
    ‖R.profile n‖ ≤ 8*(tau (distance a n)^3 + ht N^8) :=
  (R.initial p n).trans (mul_le_mul_of_nonneg_left (add_le_add
    (mark_cost (Int.natAbs_pos.mpr (sub_ne_zero.mpr z)) _) le_rfl) (by norm_num))

set_option maxHeartbeats 1350000 in
theorem Beam.spike (R : Beam N a) (p : 0 < N) (n : ℕ) :
    ‖R.profile n‖ ≤ 16*(N:ℝ)^(3/5:ℝ)*ht N^8 := by
  have z := zero_le_one.trans (ht_ge N)
  have l : 1 ≤ (N:ℝ)^(3/5:ℝ) := Real.one_le_rpow (by exact_mod_cast p) (by norm_num)
  have t : ht (cap N)^(2^2:ℕ) ≤ ht N^8 :=
    (pow_le_pow_left₀ (zero_le_one.trans (ht_ge _))
      (ht_mono (cap_pos p) (cap_top p)) _).trans (pow_le_pow_right₀ (ht_ge _) (by decide))
  have v := (Bad.moment (cap N) 2).trans (mul_le_mul (cap_le _) t
    (pow_nonneg (zero_le_one.trans (ht_ge _)) _) (by positivity))
  have m : (∑ d ∈ box (cap N), tau d^2*mark (distance a n) d) ≤
      (N:ℝ)^(3/5:ℝ) * ht N^8 :=
    le_trans (sum_le_sum (fun d _ => mul_le_of_le_one_right (sq_nonneg _)
      (show mark _ d ≤ 1 by unfold mark;split <;> simp))) v
  refine (R.initial p n).trans ?_
  linarith only [m,mul_le_mul_of_nonneg_right l (pow_nonneg z 8)]

end
end R124.Paper.Ray
end

-- R124Port.RayLog
section
namespace R124.Paper.Ray
open Finset Filter Dispersion Narrow Narrow.Placement
open Bad (tau tau_nn tau_ge tau_mono distance phi_loss)
open Sift.Cube Local
open scoped Topology Classical
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U : ℕ} {a : ℤ} {A B t x y e ξ : ℝ}
variable {I J : Finset ℕ} {K F G E : ℕ → ℂ} {f g w : ℕ → ℝ}
variable {T : Narrow.Sample} {V : Finset Point} {δ : Point → ℝ} {ϕ : StreamR → Prop}
variable {R : Beam N a}
variable {b : ℕ}

set_option maxHeartbeats 1350000 in
def saving (N k : ℕ) : ℝ := N / Real.log N^k
set_option maxHeartbeats 1350000 in
def growth (N k : ℕ) : ℝ := (N:ℝ) * Real.log N^k

set_option maxHeartbeats 1350000 in
theorem pos (h : 1 < N) : 0 < Real.log N := Real.log_pos (by exact_mod_cast h)

set_option maxHeartbeats 1350000 in
theorem log_event (x : ℝ) : ∀ᶠ N : ℕ in atTop, x ≤ Real.log N :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop x

set_option maxHeartbeats 1350000 in
theorem save_nn (N k : ℕ) : 0 ≤ saving N k :=
  div_nonneg (by positivity) (pow_nonneg (Real.log_natCast_nonneg _) _)

set_option maxHeartbeats 1350000 in
theorem grow_nn (N k : ℕ) : 0 ≤ growth N k :=
  mul_nonneg (by positivity) (pow_nonneg (Real.log_natCast_nonneg _) _)

set_option maxHeartbeats 1350000 in
theorem grow_mono (h : 1 ≤ Real.log N) (r : m ≤ n) :
    growth N m ≤ growth N n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h r) (by positivity)

set_option maxHeartbeats 1350000 in
theorem save_mono (h : 1 ≤ Real.log N) (r : m ≤ n) : saving N n ≤ saving N m :=
  div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans_le (one_le_pow₀ h))
    (pow_le_pow_right₀ h r)

set_option maxHeartbeats 1350000 in
theorem power_balance (p : 1 < N) (m n : ℕ) :
    (Real.log N)^m * saving N (n+m) = saving N n := by
  have u := pos p
  rw [saving,saving,pow_add]
  field_simp

set_option maxHeartbeats 1350000 in
theorem small_event (s : ℕ) (x : ℝ) (y : x < 1) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^x * Real.log N^s ≤ saving N k := by
  filter_upwards [logSaving (s+k) (show 0 < 1-x by linarith) zero_lt_one,
    eventually_gt_atTop 1] with N h n
  have r : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt n
  have e := pos n
  rw [saving,le_div_iff₀ (by positivity),mul_assoc,←pow_add]
  rw [one_mul] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
    (by rw [←Real.rpow_add r,show x+(1-x)=1 by ring,Real.rpow_one])

set_option maxHeartbeats 1350000 in
theorem charge_event (C : ℝ) (d k : ℕ) :
    ∀ᶠ N : ℕ in atTop, C * Real.log N^d * saving N (k+(d+1)) ≤ saving N k := by
  filter_upwards [log_event C,eventually_gt_atTop 1] with N v n
  have t := pos n
  conv_rhs => rw [←power_balance n (d+1) k,pow_succ']
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right v (by positivity)) (save_nn _ _)

set_option maxHeartbeats 1350000 in
theorem card_box (N : ℕ) : #(box N) = N := by rw [box,Nat.card_Icc];omega

set_option maxHeartbeats 1350000 in
theorem ht_double (n : 1 < N) (h : 100 ≤ Real.log N) (s : 0 < m) (u : m ≤ 32*N) :
    ht m ≤ Real.log N^2 := by
  have l : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt n
  have j := ht_mono s u
  unfold ht at j
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity) l.ne'] at j
  unfold ht
  nlinarith only [h,j,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)]

set_option maxHeartbeats 1350000 in
theorem large_log (n : 1 < N) (h : 100 ≤ Real.log N) (s : 0 < m) (u : m ≤ 32*N)
    (k : ℕ) :
    (m:ℝ)*ht m^k ≤ growth N (2*k+1) := by
  have v := mul_le_mul (Nat.cast_le (α:=ℝ) |>.mpr u)
    (pow_le_pow_left₀ (zero_le_one.trans (ht_ge _)) (ht_double n h s u) k)
    (pow_nonneg (zero_le_one.trans (ht_ge _)) _) (by positivity)
  refine v.trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,growth,pow_succ' _ (2*k),pow_mul]
  have y : 32 ≤ Real.log N := by linarith only [h]
  have l := pos n
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right y
    (by positivity : 0 ≤ (N:ℝ))) (by positivity)) (le_of_eq (by ring))

set_option maxHeartbeats 1350000 in
theorem point_event (j : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ n ∈ box (16*N),
    tau n^j ≤ (N:ℝ)^(3/10:ℝ) := by
  filter_upwards [eventually_gt_atTop 1,log_event 100,
      logSaving (2*2^(j*4)+1) (by norm_num : (0:ℝ)<1/5) zero_lt_one] with N h e t n b
  have z := tau_nn n
  have r : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ)≠0)).mp
  rw [←pow_mul,← Real.rpow_mul_natCast (by positivity)]
  have y := (Bad.moment (16*N) (j*4)).trans
    (large_log h e (by omega) (by omega) _)
  rw [one_mul] at t
  refine (single_le_sum (f:=fun n => tau n^(j*4)) (fun n _ => pow_nonneg (tau_nn n) _) b).trans
    (y.trans ((mul_le_mul_of_nonneg_left t r.le).trans_eq ?_))
  rw [show (3/10:ℝ)*(↑(4:ℕ):ℝ) = 1+(1/5:ℝ) by norm_num,Real.rpow_add r,Real.rpow_one]

end
end R124.Paper.Ray
end

-- R124Port.RayEnvelope
section
namespace R124.Paper.Ray
open Finset Filter Dispersion Narrow Narrow.Placement
open Bad (tau tau_nn tau_ge tau_mono distance phi_loss)
open Sift.Cube Local
open scoped Topology Classical
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U : ℕ} {a : ℤ} {A B t x y e ξ : ℝ}
variable {I J : Finset ℕ} {K F G E : ℕ → ℂ} {f g w : ℕ → ℝ}
variable {T : Narrow.Sample} {V : Finset Point} {δ : Point → ℝ} {ϕ : StreamR → Prop}
variable {R : Beam N a}
variable {b : ℕ}

set_option maxHeartbeats 1350000 in
def guardMass (N : ℕ) (a : ℤ) (j n : ℕ) : ℝ :=
  tau n^j * (8 * (tau (distance a n)^3 + ht N^8))

set_option maxHeartbeats 1350000 in
theorem guard_nn (N : ℕ) (a : ℤ) (j n : ℕ) : 0 ≤ guardMass N a j n := by
  have u := tau_nn n
  have v := tau_nn (distance a n)
  unfold guardMass
  positivity

set_option maxHeartbeats 1350000 in
theorem guard_dom (N : ℕ) (a : ℤ) (n j : ℕ) :
    (guardMass N a j n)^2 ≤ 128*(tau n^(j*4) + tau (distance a n)^12 + ht N^32) := by
  have c (x y z : ℝ) : (x*(8*(y+z)))^2 ≤ 128*(x^4+y^4+z^4) := by
    nlinarith only [sq_nonneg (x^2-y^2),sq_nonneg (x^2-z^2),sq_nonneg (x*y-x*z),
      sq_nonneg (y^2),sq_nonneg (z^2)]
  unfold guardMass
  convert c (tau n^j) (tau (distance a n)^3) (ht N^8) using 1;ring

set_option maxHeartbeats 1350000 in
def degree (j : ℕ) := 2*2^(j*4)+9000

set_option maxHeartbeats 1350000 in
theorem grow_step (l : 1000 ≤ Real.log N) (p : ℕ) : 1000*growth N p ≤ growth N (p+1) := by
  rw [mul_comm 1000,growth,growth,pow_succ,←mul_assoc]
  exact mul_le_mul_of_nonneg_left l (grow_nn N p)

set_option maxHeartbeats 1350000 in
theorem guard_moment (N₀ : 1 < N) (l : 1000 ≤ Real.log N) (d : a.natAbs ≤ N) (j : ℕ) :
    ∑ n ∈ box (16*N), guardMass N a j n^2 ≤ growth N (degree j+1) := by
  have p : 100 ≤ Real.log N := by linarith
  have w : 1 ≤ Real.log N := by linarith
  have y := (Bad.moment (16*N) (j*4)).trans ((large_log N₀ p (by omega) (by omega) _).trans
    (grow_mono w (show 2*2^(j*4)+1 ≤ degree j by unfold degree;omega)))
  have t := Bad.shifted (X:=16*N) (Y:=32*N) a 11 (by omega)
  rw [mul_assoc] at t
  have u := t.trans (mul_le_mul_of_nonneg_left ((large_log N₀ p (by omega) le_rfl _).trans
    (grow_mono w (show 2*2^12+1 ≤ degree j by unfold degree;omega))) zero_le_two)
  have z : (∑ _ ∈ box (16*N), ht N^32) ≤ growth N (degree j) := by
    rw [sum_const,nsmul_eq_mul,card_box]
    have q := ht_mono (show 0 < N by omega) (show N ≤ 16*N by omega)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans (ht_ge _)) q 32) (Nat.cast_nonneg (α:=ℝ) _)).trans ?_
    exact (large_log N₀ p (by omega) (by omega) _).trans
      (grow_mono w (by unfold degree;omega))
  refine (sum_le_sum (fun n _ => guard_dom N a n j)).trans (le_trans ?_ (grow_step l _))
  rw [←mul_sum,sum_add_distrib,sum_add_distrib]
  have b {x y z t : ℝ} (a : x ≤ t) (b : y ≤ 2*t) (c : z ≤ t) (e : 0 ≤ t) :
      128*(x+y+z) ≤ 1000*t := by linarith
  norm_num only [show (11:ℕ)+1=12 from rfl] at u
  exact b y u z (grow_nn N (degree j))

set_option maxHeartbeats 1350000 in
theorem guard_small (N₀ : 1 < N) (l : 1000 ≤ Real.log N) (d : a.natAbs ≤ N)
    (sub : I ⊆ box (16*N)) (c : (#I:ℝ) ≤ saving N (degree j+1+2*k)) :
    ∑ n ∈ I, guardMass N a j n ≤ saving N k := by
  have g := (sum_le_sum_of_subset_of_nonneg (f:=fun n => guardMass N a j n^2) sub
    (fun _ _ _ => sq_nonneg _)).trans (guard_moment N₀ l d j)
  refine le_of_sq_le_sq (sq_sum_le_card_mul_sum_sq.trans
    ((mul_le_mul c g (sum_nonneg (fun _ _ => sq_nonneg _)) (save_nn _ _)).trans_eq ?_))
    (save_nn _ _)
  have q := pos N₀
  rw [saving,growth,saving,pow_add _ (degree j+1),mul_comm 2 k,pow_mul]
  field_simp

set_option maxHeartbeats 1350000 in
theorem guard_large (N₀ : 1 < N) (l : 1000 ≤ Real.log N) (d : a.natAbs ≤ N)
    (sub : I ⊆ box (16*N)) (j : ℕ) :
    ∑ n ∈ I, guardMass N a j n ≤ growth N (degree j+2) := by
  have g := (sum_le_sum_of_subset_of_nonneg (f:=fun n => guardMass N a j n^2) sub
    (fun _ _ _ => sq_nonneg _)).trans (guard_moment N₀ l d j)
  have p : (↑(#I):ℝ) ≤ 16*N := by exact_mod_cast (card_le_card sub).trans_eq (card_box _)
  have c := sum_le_sum (s:=I) (f:=guardMass N a j) (g:=fun n => 1+guardMass N a j n^2)
    (fun n _ => by nlinarith only [sq_nonneg (1-guardMass N a j n)])
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at c
  have y : (N:ℝ) ≤ growth N (degree j+1) := by
    simpa [growth] using (grow_mono (N:=N) (by linarith : 1 ≤ Real.log N) (Nat.zero_le (degree j+1)))
  linarith only [c,p,g,y,grow_nn N (degree j+1),grow_step l (degree j+1)]

end
end R124.Paper.Ray
end

-- R124Port.RayThin
section
namespace R124.Paper.Ray
open Finset Filter Dispersion Narrow Narrow.Placement
open Bad (tau tau_nn tau_ge tau_mono distance phi_loss)
open Sift.Cube Local
open scoped Topology Classical
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U : ℕ} {a : ℤ} {A B t x y e ξ : ℝ}
variable {I J : Finset ℕ} {K F G E : ℕ → ℂ} {f g w : ℕ → ℝ}
variable {T : Narrow.Sample} {V : Finset Point} {δ : Point → ℝ} {ϕ : StreamR → Prop}
variable {R : Beam N a}
variable {b : ℕ}

set_option maxHeartbeats 1350000 in
def demand (j k : ℕ) := degree j+1+2*(k+1)

set_option maxHeartbeats 1350000 in
theorem Beam.on_spike (j k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {a : ℤ} (R : Beam N a), ∀ n ∈ box (16*N),
    tau n^j * ‖R.profile n‖ ≤ saving N k := by
  filter_upwards [point_event j,small_event 17 (9/10) (by norm_num) k,
    log_event 100,eventually_gt_atTop 1] with N z y e p a R n h
  have u := tau_nn n
  have v := Nat.zero_lt_of_lt p
  have t : (0:ℝ)<N := by exact_mod_cast v
  have l := pos p
  have f := mul_le_mul (z n h) (R.spike v n) (norm_nonneg _) (by positivity)
  refine f.trans (le_trans ?_ y)
  have g := mul_le_mul (by linarith only [e] : 16 ≤ Real.log N)
    (pow_le_pow_left₀ (zero_le_one.trans (ht_ge _)) (ht_double p e v (by omega)) 8)
    (by positivity) l.le
  have q := mul_le_mul_of_nonneg_left g (show 0 ≤ (N:ℝ)^(3/10:ℝ)*(N:ℝ)^(3/5:ℝ) by positivity)
  conv_rhs => rw [show (9/10:ℝ) = 3/10+3/5 by norm_num,Real.rpow_add t]
  convert q using 1 <;> ring

set_option maxHeartbeats 1350000 in
theorem isolate_spike (R : Beam N a) (h : 1 < N) (s : I ⊆ box (16*N))
    (r : ∀ n ∈ box (16*N), tau n^j * ‖R.profile n‖ ≤ saving N k) :
    ∑ n ∈ I, tau n^j*‖R.profile n‖ ≤ (∑ n ∈ I, guardMass N a j n) + saving N k := by
  calc
    _ ≤ ∑ n ∈ I, (guardMass N a j n + if a.natAbs = n then saving N k else 0) := by
      refine sum_le_sum fun n u => ?_
      by_cases t : (n:ℤ) = a
      · rw [ite_eq_left (by omega)]
        exact (r n (s u)).trans (le_add_of_nonneg_left (guard_nn _ _ _ _))
      have y := mul_le_mul_of_nonneg_left (R.normal (Nat.zero_lt_of_lt h) t)
        (pow_nonneg (tau_nn n) j)
      exact y.trans (le_add_of_nonneg_right (by split;exact save_nn _ _;exact le_rfl))
    _ ≤ _ := by
      rw [sum_add_distrib,sum_ite_eq]
      exact add_le_add le_rfl (by split;exact le_rfl;exact save_nn _ _)

set_option maxHeartbeats 1350000 in
theorem save_two (l : 2 ≤ Real.log N) (h : 1 < N) (k : ℕ) :
    saving N (k+1)+saving N (k+1) ≤ saving N k := by
  have y := power_balance h 1 k
  rw [pow_one] at y
  rw [←two_mul]
  exact (mul_le_mul_of_nonneg_right l (save_nn _ _)).trans_eq y

set_option maxHeartbeats 1350000 in
theorem thin (j k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {a : ℤ}, a.natAbs ≤ N → ∀ (R : Beam N a),
    ∀ I ⊆ box (16*N), (#I:ℝ) ≤ saving N (demand j k) →
    ∑ n ∈ I, tau n^j*‖R.profile n‖ ≤ saving N k := by
  filter_upwards [Beam.on_spike j (k+1),log_event 1000,eventually_gt_atTop 1]
    with N y l n a d R I u t
  exact (isolate_spike R n u (y R)).trans ((add_le_add (guard_small n l d u t) le_rfl).trans
    (save_two (by linarith only [l]) n k))

set_option maxHeartbeats 1350000 in
theorem all_cost (j : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {a : ℤ}, a.natAbs ≤ N → ∀ (R : Beam N a),
    ∀ I ⊆ box (16*N), ∑ n ∈ I, tau n^j*‖R.profile n‖ ≤ growth N (degree j+3) := by
  filter_upwards [Beam.on_spike j 0,log_event 1000,eventually_gt_atTop 1] with N y l n a d R I u
  have x : saving N 0 ≤ growth N (degree j+2) := by
    simpa only [growth,saving,pow_zero,mul_one,div_one] using
      grow_mono (N:=N) (by linarith : 1 ≤ Real.log N) (Nat.zero_le (degree j+2))
  refine (isolate_spike R n u (y R)).trans ((add_le_add (guard_large n l d u j) x).trans ?_)
  linarith only [grow_step l (degree j+2),grow_nn N (degree j+2)]

end
end R124.Paper.Ray
end

-- R124Port.RayNeeds
section
namespace R124.Paper.Ray
open Finset Filter Dispersion Narrow Narrow.Placement
open Bad (tau tau_nn tau_ge tau_mono distance phi_loss)
open Sift.Cube Local
open scoped Topology Classical
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U : ℕ} {a : ℤ} {A B t x y e ξ : ℝ}
variable {I J : Finset ℕ} {K F G E : ℕ → ℂ} {f g w : ℕ → ℝ}
variable {T : Narrow.Sample} {V : Finset Point} {δ : Point → ℝ} {ϕ : StreamR → Prop}
variable {R : Beam N a}
open Goldbach.Dyadic2k.HighModulus
variable {α : ℝ} {b : ℕ} {u : Model.Input} {o : Model.Knot} {ν : ℕ → ℕ → ℝ}

set_option maxHeartbeats 1350000 in
def Medium (R : Beam N a) (k : ℕ) :=
  ∀ j : ℕ, let H := 2^j
    Close N H → H ≤ 16*N →
    ∀ M U, H ≤ 10000000*M*U → M*U ≤ H → 0 < U →
    0.003 ≤ r6Log H U → r6Log H U ≤ 0.334 →
    ∀ c β γ, Moving.Cluster M β → Moving.Short H U W c 0 a γ →
    (∀ m n, β m ≠ 0 → γ n ≠ 0 → m*n < H) →
    ‖∑ m ∈ (Ioc M (2*M)).filter Odd, ∑ n ∈ Ioc U (2*U),
      (β m:ℂ)*(γ n:ℂ)*R.profile (m*n)‖ ≤ saving N k

set_option maxHeartbeats 1350000 in
theorem Medium.lower (u : Medium R k) (h : j ≤ k) (e : 1 ≤ Real.log N) : Medium R j :=
  fun b t d M U c v w y z i f g s q r =>
    (u b t d M U c v w y z i f g s q r).trans (save_mono e h)

set_option maxHeartbeats 1350000 in
theorem transfer {P : ℕ → Prop} (t : ∀ᶠ j : ℕ in atTop, P j) :
    ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, Close N (2^j) → P j := by
  obtain ⟨m,v⟩ := eventually_atTop.1 t
  filter_upwards [log_event (2*Real.log (↑(2^m:ℕ):ℝ)+1)] with N y j c
  apply v
  by_contra! w
  have p := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) w.le
  have x := Real.log_le_log (by positivity : 0 < (↑(2^j:ℕ):ℝ)) (Nat.cast_le.mpr p)
  linarith only [y,x,c.hi,c.pos]

set_option maxHeartbeats 1350000 in
theorem saving_compare (k : ℕ) (l : 1 < N) (h : Close N H)
    (b : H ≤ 16*N) (c : 32 * 2^k ≤ Real.log N) :
    saving H (k+1) ≤ saving N k := by
  have t := pos l
  have u := h.pos
  have y := pow_le_pow_left₀ t.le
    (by linarith only [h.hi,u] : Real.log N ≤ 2*Real.log H) k
  have z := mul_le_mul (Nat.cast_le (α:=ℝ) |>.mpr b) y (by positivity) (by positivity)
  rw [saving,saving,div_le_div_iff₀ (by positivity) (by positivity)]
  refine z.trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow,pow_succ]
  have x : 16 * 2^k ≤ Real.log H := by linarith only [c,h.hi,h.pos]
  linarith only [mul_le_mul_of_nonneg_right x (by positivity : 0 ≤ (N:ℝ)*Real.log H^k)]

set_option maxHeartbeats 1350000 in
theorem medium_event (hg : Center.PrimitiveGRH) (x : 0 < ξ) (k r : ℕ) (v : Tensor.Tame ϕ) :
    ∀ᶠ N : ℕ in atTop, ∀ T : Narrow.Sample, T.N = N → T.ξ = ξ →
    ∀ {a : ℤ}, a ≠ 0 → a.natAbs ≤ N → ∀ (y : a.natAbs = T.d)
    (h : Regular T r ϕ) (V δ) (g : Cover T.N T.d T.ξ V δ),
      Medium (formed h g y) k := by
  filter_upwards [transfer (path_saving hg (k+1) 0 r v x),log_event (32*2^k),
    eventually_gt_atTop 1] with N t e n T rfl tx a p u y w V δ g
  intro j H h b M U i q l w₀ w₁ c β γ f d z
  rw [← Beam.bilinear]
  exact (t j h T tx h w a p y u M U i q l w₀ w₁ c β γ f d z V δ g).trans
    (saving_compare k n h b e)

set_option maxHeartbeats 1350000 in
def SumAP (R : Beam N a) (y c : ℕ) (f : ℕ → ℝ) :=
  ∑ n ∈ box y with n % W = c, (f n:ℂ) * R.profile n

set_option maxHeartbeats 1350000 in
def Law (ν : ℕ → ℕ → ℝ) :=
  ∀ k, ∃ j, ∀ᶠ N : ℕ in atTop, ∀ {a : ℤ}, a ≠ 0 → a.natAbs ≤ N →
    ∀ (R : Beam N a), Medium R j → ∀ y ≤ N, ∀ c ∈ Moment.units W,
      ‖SumAP R y c (ν N)‖ ≤ saving N k

set_option maxHeartbeats 1350000 in
def actualPrime (_ n : ℕ) : ℝ := if n.Prime then 1 else 0
set_option maxHeartbeats 1350000 in
def actualModel (u : Model.Input) (N n : ℕ) : ℝ :=
  (if Model.rough N u.M (Model.firstQ u) n then
    (actualPrime N n - Model.divisorSum u N n)^2 else 0) / Model.mixture u N n

set_option maxHeartbeats 1350000 in
theorem compact_eq (u : Model.Input) (N n : ℕ) :
    Narrow.Companion.beta u N n = Sift.unit N * actualModel u N n := by
  unfold Narrow.Companion.beta Sift.unit actualModel Model.model actualPrime
  split_ifs <;> ring

end
end R124.Paper.Ray
end

-- R124Port.RayClasses
section
namespace R124.Paper.Ray
open Finset Filter Dispersion Narrow Narrow.Placement
open Bad (tau tau_nn tau_ge tau_mono distance phi_loss)
open Sift.Cube Local
open scoped Topology Classical
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U : ℕ} {a : ℤ} {A B t x y e ξ : ℝ}
variable {I J : Finset ℕ} {K F G E : ℕ → ℂ} {f g w : ℕ → ℝ}
variable {T : Narrow.Sample} {V : Finset Point} {δ : Point → ℝ} {ϕ : StreamR → Prop}
variable {R : Beam N a}
open Goldbach.Dyadic2k.HighModulus
variable {α : ℝ} {b : ℕ} {u : Model.Input} {o : Model.Knot} {ν : ℕ → ℕ → ℝ}

open Narrow.Companion
variable {s₀ : Narrow.Companion.Test N} {w₀ : Point → ℝ}

set_option maxHeartbeats 1350000 in
def shift (s : Narrow.Companion.Test N) : ℤ :=
  if s.rev then s.a.d else -(s.a.d:ℤ)

set_option maxHeartbeats 1350000 in
theorem abs_shift (s : Narrow.Companion.Test N) : (shift s).natAbs = s.a.d := by
  unfold shift;split <;> simp

set_option maxHeartbeats 1350000 in
theorem shift_ne (s : Narrow.Companion.Test N) : shift s ≠ 0 :=
  Int.natAbs_ne_zero.mp (by rw [abs_shift];exact s.a.pd.ne')

set_option maxHeartbeats 1350000 in
theorem shift_le (s : Narrow.Companion.Test N) : (shift s).natAbs ≤ N := by
  rw [abs_shift];exact s.a.dn

set_option maxHeartbeats 1350000 in
theorem shifted_mate (s : Narrow.Companion.Test N) (m q : ℕ) :
    q ∣ s.mate m ↔ (q:ℤ) ∣ (m:ℤ) - shift s := by
  rw [Int.natCast_dvd]
  have x : s.mate m = ((m:ℤ)-shift s).natAbs := by
    unfold Narrow.Companion.Test.mate shift; split <;> omega
  rw [x]

set_option maxHeartbeats 1350000 in
theorem class_unit (s : Narrow.Companion.Test N) : s.residue ∈ Moment.units W := by
  rw [Moment.unit_mem,Narrow.Companion.Test.residue]
  split
  · refine ⟨Nat.mod_lt _ W_pos,?_⟩
    have v (x : ℕ) : (x % W).Coprime W ↔ x.Coprime W := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm x W,Nat.gcd_rec W x]
    exact (v _).mpr s.a.y
  exact ⟨mem_range.mp s.a.wheel,s.a.x⟩

set_option maxHeartbeats 1350000 in
theorem delta_formula (s : Narrow.Companion.Test N) (q : ℕ) :
    (s.delta q:ℂ) = ∑ x ∈ s.domain, (s.f x:ℂ)*diff (shift s) x q := by
  unfold Narrow.Companion.Test.delta Narrow.Companion.Test.raw Narrow.Companion.Test.reduced
  rw [sum_div,←sum_sub_distrib,Complex.ofReal_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [diff,Bad.discrepancy,Spectral.hit,Bad.uniform,Nat.cast_one,one_mul,
    Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast]
  have h : Nat.Coprime 1 q := by simp
  by_cases y : q ∣ s.mate n
  · have v := (shifted_mate s n q).mp y
    by_cases u : n.Coprime q
    · rw [ite_eq_left y,ite_eq_left u,ite_eq_left v,ite_eq_left ⟨u,h⟩]
      ring
    rw [ite_eq_left y,ite_eq_right u,ite_eq_left v,ite_eq_right (fun x => u x.1)]
    simp
  have v := mt (shifted_mate s n q).mpr y
  by_cases u : n.Coprime q
  · rw [ite_eq_right y,ite_eq_left u,ite_eq_right v,ite_eq_left ⟨u,h⟩]
    simp;ring
  rw [ite_eq_right y,ite_eq_right u,ite_eq_right v,ite_eq_right (fun x => u x.1)]
  simp

set_option maxHeartbeats 1350000 in
theorem test_eq (s : Narrow.Companion.Test N) (R : Beam N (shift s)) :
    R.op (fun q => (s.delta q:ℂ)) = SumAP R N s.residue s.f := by
  simp_rw [delta_formula]
  exact R.apply_total s.domain (fun n => (s.f n:ℂ)) id

set_option maxHeartbeats 1350000 in
theorem model_eq (h : u ∈ Model.models) (a : Narrow.Row N) (v : Bool) (R : Beam N (shift (onRow h a v))) :
    let s := onRow h a v
    R.op (fun q => (s.delta q:ℂ)) = (Sift.unit N:ℂ) * SumAP R N s.residue (actualModel u N) := by
  intro s
  rw [test_eq,SumAP,SumAP,mul_sum]
  exact sum_congr rfl fun i _ => by
    change (Narrow.Companion.beta u N i:ℂ) * _ = _
    rw [compact_eq,Complex.ofReal_mul,mul_assoc]

set_option maxHeartbeats 1350000 in
theorem prime_eq (a : Narrow.Row N) (R : Beam N (shift (onPrime a))) :
    let s := onPrime a
    R.op (fun q => (s.delta q:ℂ)) =
      (Sift.unit N:ℂ) * SumAP R (Sift.endpoint N a.ij) s.residue (actualPrime N) := by
  intro s
  rw [test_eq,SumAP,SumAP,mul_sum]
  have h : (box (Sift.endpoint N a.ij)).filter (fun i => i % W = s.residue) ⊆
      (box N).filter (fun i => i % W = s.residue) :=
    filter_subset_filter _ (Icc_subset_Icc le_rfl (Nat.sub_le _ _))
  symm
  refine (sum_congr (s₁:=(box (Sift.endpoint N a.ij)).filter (fun i => i % W = s.residue))
    rfl ?_).trans (sum_subset h ?_)
  · intro i u
    change _ = (↑(if i.Prime ∧ i ≤ Sift.endpoint N a.ij then Sift.unit N else 0 : ℝ):ℂ) * _
    have b := (mem_Icc.mp (mem_filter.mp u).1).2
    by_cases p : i.Prime <;> simp [actualPrime,p,b]
  intro i y b
  have t : ¬ i ≤ Sift.endpoint N a.ij := fun p => b (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp y).1).1,p⟩,(mem_filter.mp y).2⟩)
  change (↑(if i.Prime ∧ i ≤ Sift.endpoint N a.ij then Sift.unit N else 0 : ℝ):ℂ) * _ = _
  simp [t]

end
end R124.Paper.Ray
end

-- R124Port.RayTarget
section
namespace R124.Paper.Ray
open Finset Filter Dispersion Narrow Narrow.Placement
open Bad (tau tau_nn tau_ge tau_mono distance phi_loss)
open Sift.Cube Local
open scoped Topology Classical
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U : ℕ} {a : ℤ} {A B t x y e ξ : ℝ}
variable {I J : Finset ℕ} {K F G E : ℕ → ℂ} {f g w : ℕ → ℝ}
variable {T : Narrow.Sample} {V : Finset Point} {δ : Point → ℝ} {ϕ : StreamR → Prop}
variable {R : Beam N a}
open Goldbach.Dyadic2k.HighModulus
variable {α : ℝ} {b : ℕ} {u : Model.Input} {o : Model.Knot} {ν : ℕ → ℕ → ℝ}

open Narrow.Companion
variable {s₀ : Narrow.Companion.Test N} {w₀ : Point → ℝ}

open Narrow.Density Gauge
variable {w₁ : Point → ℝ}

set_option maxHeartbeats 1350000 in
def Matches (s : Narrow.Companion.Test N) (ν : ℕ → ℕ → ℝ) : Prop :=
  ∃ y ≤ N, ∀ R : Beam N (shift s), R.op (fun q => (s.delta q:ℂ)) =
    (Sift.unit N:ℂ) * SumAP R y s.residue (ν N)

set_option maxHeartbeats 1350000 in
theorem matches_prime (a : Narrow.Row N) : Matches (onPrime a) actualPrime :=
  ⟨_,Nat.sub_le _ _,prime_eq _⟩

set_option maxHeartbeats 1350000 in
theorem matches_model (h : u ∈ Model.models) (a : Narrow.Row N) (v : Bool) :
    Matches (onRow h a v) (actualModel u) := ⟨N,le_rfl,model_eq _ _ _⟩

set_option maxHeartbeats 1350000 in
theorem Law.sized (h : Law ν) (v : 0 < e) :
    ∃ j, ∀ᶠ N : ℕ in atTop, ∀ (s : Narrow.Companion.Test N), Matches s ν →
      ∀ R : Beam N (shift s), Medium R j →
      ‖R.op (fun q => (s.delta q:ℂ))‖ ≤ e := by
  obtain ⟨j,x⟩ := h 3
  refine ⟨j,?_⟩
  filter_upwards [x,log_event (1/e),eventually_gt_atTop 1] with N t l p s m R u
  obtain ⟨n,k,w⟩ := m
  have a := t (shift_ne s) (shift_le s) R u _ k _ (class_unit s)
  rw [w R,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Sift.unit_nn _)]
  refine (mul_le_mul_of_nonneg_left a (Sift.unit_nn _)).trans ?_
  have y := pos p
  have r : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt p
  rw [Sift.unit,saving]
  rw [div_le_iff₀ v] at l
  field_simp
  nlinarith only [l]

set_option maxHeartbeats 1350000 in
theorem Law.branch (h : Law ν) (v : 0 < e) (hg : Center.PrimitiveGRH)
    (d : Ready α ξ) (x : α ≤ 1/10^7) (t : Tensor.Tame ϕ) (r : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ T : Narrow.Sample, T.N = N → T.ξ = ξ → Regular T r ϕ →
    ∀ (s : Narrow.Companion.Test N), s.a.d = T.d → Matches s ν →
    ∀ w : Point → ℝ, (∀ B ∈ support (table s.a ξ) (Density.scale N α), |w B| ≤ 1) →
    ∀ b, |tally T r ϕ (driven s.a α ξ w (compDelta s) b)| ≤ e := by
  obtain ⟨j,z⟩ := h.sized v
  filter_upwards [z,medium_event hg d.positive j r t] with N y m T rfl tx g s l a w p b
  have c := polynomial d x p b
  let V := Lcm.pool (table s.a ξ) (Density.scale T.N α)
  let δ := Lcm.row (table s.a ξ) (Density.scale T.N α) w b (tail (ξ/α))
  have f : Cover T.N T.d T.ξ V δ := by rw [←l,tx];exact c
  have u := (abs_shift s).trans l
  have q := m T rfl tx (shift_ne s) (shift_le s) u g V δ f
  rw [←Real.norm_eq_abs,←Complex.norm_real,true_tally]
  exact y s a _ q

set_option maxHeartbeats 1350000 in
theorem paths_add {i : ℕ} (p : 0 < e) (f : ℕ → ℝ)
    (v : ∀ j ∈ range i, |f j| ≤ e/((i:ℝ)+1)) :
    |∑ j ∈ range i, f j| ≤ e := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ v).trans ?_)
  rw [card_range,nsmul_eq_mul,←mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

end
end R124.Paper.Ray
end

-- R124Port.RayResult
section
namespace R124.Paper.Ray
open Finset Filter Dispersion Narrow Narrow.Placement
open Bad (tau tau_nn tau_ge tau_mono distance phi_loss)
open Sift.Cube Local
open scoped Topology Classical
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U : ℕ} {a : ℤ} {A B t x y e ξ : ℝ}
variable {I J : Finset ℕ} {K F G E : ℕ → ℂ} {f g w : ℕ → ℝ}
variable {T : Narrow.Sample} {V : Finset Point} {δ : Point → ℝ} {ϕ : StreamR → Prop}
variable {R : Beam N a}
open Goldbach.Dyadic2k.HighModulus
variable {α : ℝ} {b : ℕ} {u : Model.Input} {o : Model.Knot} {ν : ℕ → ℕ → ℝ}

open Narrow.Companion
variable {s₀ : Narrow.Companion.Test N} {w₀ : Point → ℝ}

open Narrow.Density Gauge
variable {w₁ : Point → ℝ}

set_option maxHeartbeats 1350000 in
theorem use_width {g : ℝ → ℝ → Prop}
    (h : ∀ α ξ, Ready α ξ → ξ ≤ η → α ≤ 1/10^7 → g α ξ) : Available g := by
  refine ⟨1/10^7,by norm_num,?_⟩
  intro α a v τ y
  obtain ⟨ξ,r,s⟩ := Tree.choose_width a (lt_min y Gauge.ep)
  obtain ⟨s,t⟩ := le_min_iff.mp s
  exact ⟨ξ,r,s,t,h α ξ r t v.le⟩

set_option maxHeartbeats 1350000 in
theorem prime_result (hg : Center.PrimitiveGRH) (h : Law actualPrime) :
    Available primesOnly := by
  apply use_width
  intro α ξ d p t ε l
  let D := Narrow.Sample.depth ξ
  have q : 0 < ε/((D:ℝ)+1) := by positivity
  have v := (eventually_all_finset (range D)).mpr (fun i _ =>
    h.branch q hg d t ((triple_tame i).and (guard_tame (i+3) α)) (i+3))
  filter_upwards [v] with N w a m u b
  erw [live,prime_total (a.actual m) _ p α]
  refine paths_add l _ ?_
  intro i y
  exact w i y (a.actual m) rfl rfl (regular_prime (T:=a.actual m) (α:=α) p (by linarith only [t]) y)
    (onPrime a) rfl (matches_prime a) u b _

set_option maxHeartbeats 1350000 in
theorem square_result (hg : Center.PrimitiveGRH) (b : u ∈ Model.models)
    (h : Law (actualModel u)) : LargeSquares b := by
  intro k m
  apply use_width
  intro α ξ d p t ε l
  let D := Narrow.Sample.depth ξ
  let y := Narrow.Companion.cap u k
  have b₀ : y ≤ Adapt.mu := (cap_ok b m).2.2
  have q : 0 < ε/((D:ℝ)+1) := by positivity
  have v := (eventually_all_finset (range D)).mpr (fun i _ =>
    h.branch q hg d t ((single_tame i y).and (guard_tame (i+1) α)) (i+1))
  filter_upwards [v] with N w a rev z u₀ d'
  erw [live,square_total ((onRow b a rev).actual z) _ p b₀ α]
  refine paths_add l _ ?_
  intro i t₁
  exact w i t₁ ((onRow b a rev).actual z) rfl rfl (regular_square (T:=(onRow b a rev).actual z) (α:=α) p (by linarith only [t]) b₀ t₁)
    (onRow b a rev) rfl (matches_model b a rev) u₀ d' _

open Model Center
set_option maxHeartbeats 1350000 in
structure Goal : Prop where
  localFactors : Center.FiniteLocal
  diagonal : momentD W weight ≤ 1.32
  differences : Upper mainOff 1.00934
  primes : Law actualPrime
  weights : ∀ u ∈ models, Subtable.small u.pos = true → Law (actualModel u)
  numbers : ∀ u ∈ models, Subtable.small u.pos = true → Rough.RangeTest u

set_option maxHeartbeats 1350000 in
theorem result (hg : Center.PrimitiveGRH) (h : Goal) : Existence :=
  large_suffices hg ⟨h.localFactors,h.diagonal,h.differences,prime_result hg h.primes,
    fun u b v => square_result hg b (h.weights u b v),h.numbers⟩

end
end R124.Paper.Ray
end

-- R124Port.SlabProduct
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}

set_option maxHeartbeats 1600000 in
abbrev AF := ArithmeticFunction ℝ
variable {F G P V : AF}

set_option maxHeartbeats 1600000 in
theorem scale_apply (x : ℝ) (F : AF) (n : ℕ) : (x • F) n = x * F n := rfl

set_option maxHeartbeats 1600000 in
theorem conv (F G : AF) (n : ℕ) : (F*G) n = ∑ d ∈ n.divisors, F d * G (n/d) := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun i j => F i * G j)]

set_option maxHeartbeats 1600000 in
theorem mul_local (h : ∀ d ∈ n.divisors, F d = P d) (t : ∀ d ∈ n.divisors, G d = V d) :
    (F*G) n = (P*V) n := by
  rw [conv,conv]
  refine sum_congr rfl fun i v => ?_
  obtain ⟨y,b⟩ := Nat.mem_divisors.mp v
  rw [h _ v,t _ (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd y,b⟩)]

set_option maxHeartbeats 1600000 in
theorem factor (h : (F*G) n ≠ 0) :
    ∃ i j, i*j=n ∧ F i ≠ 0 ∧ G j ≠ 0 := by
  rw [ArithmeticFunction.mul_apply] at h
  obtain ⟨x,t,z⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨_,_,(Nat.mem_divisorsAntidiagonal.mp t).1,left_ne_zero_of_mul z,right_ne_zero_of_mul z⟩

set_option maxHeartbeats 1600000 in
theorem positive (h : F n ≠ 0) : 0 < n := Nat.pos_of_ne_zero (by rintro rfl;simp at h)

set_option maxHeartbeats 1600000 in
def strip (Z : ℕ) (F : AF) : AF :=
  ⟨fun n => if Model.rough Z 1 1 n then F n else 0,by simp⟩

set_option maxHeartbeats 1600000 in
theorem strip_value (Z : ℕ) (F : AF) (n : ℕ) :
    strip Z F n = if Model.rough Z 1 1 n then F n else 0 := rfl

set_option maxHeartbeats 1600000 in
theorem rough_factor (Z : ℕ) (p : 0 < n) (q : 0 < m) :
    Model.rough Z 1 1 (n*m) ↔ Model.rough Z 1 1 n ∧ Model.rough Z 1 1 m := by
  rw [Wedge.all_factors (Nat.mul_pos p q),Wedge.all_factors p,Wedge.all_factors q]
  constructor
  · exact fun r => ⟨fun i h u => r i h (dvd_mul_of_dvd_left u _),
      fun i h u => r i h (dvd_mul_of_dvd_right u _)⟩
  rintro ⟨u,v⟩ i h b
  exact (h.dvd_mul.mp b).elim (u _ h) (v _ h)

set_option maxHeartbeats 1600000 in
theorem strip_mul (Z : ℕ) (F G : AF) : strip Z (F*G) = strip Z F * strip Z G := by
  ext n
  rw [strip_value,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply,ite_sum_zero]
  refine sum_congr rfl fun u b => ?_
  obtain ⟨e,p⟩ := Nat.mem_divisorsAntidiagonal.mp b
  have t := Nat.pos_of_ne_zero (e.symm ▸ p : u.1*u.2 ≠ 0)
  rw [strip_value,strip_value,←e]
  simp only [rough_factor Z (Nat.pos_of_mul_pos_right t) (Nat.pos_of_mul_pos_left t),ite_and,
    ite_mul,mul_ite,mul_zero,zero_mul]
  split_ifs <;> rfl

set_option maxHeartbeats 1600000 in
theorem strip_one (Z : ℕ) : strip Z 1 = 1 := by
  ext n
  by_cases h : n=1
  · subst n
    rw [strip_value,ite_eq_left (show Model.rough Z 1 1 1 from .inl rfl)]
  simp [strip_value,h]

set_option maxHeartbeats 1600000 in
theorem strip_smul (Z : ℕ) (x : ℝ) (F : AF) : strip Z (x • F) = x • strip Z F := by
  ext i
  simp only [strip_value,scale_apply,mul_ite,mul_zero]

set_option maxHeartbeats 1600000 in
def short (s t : ℕ) (F : AF) : AF :=
  ⟨fun n => if n ∈ Ioc s t then F n else 0,by simp⟩

set_option maxHeartbeats 1600000 in
theorem short_apply (s t : ℕ) (F : AF) (n : ℕ) :
    short s t F n = if n ∈ Ioc s t then F n else 0 := rfl

set_option maxHeartbeats 1600000 in
theorem short_mem (h : short s t F n ≠ 0) : n ∈ Ioc s t ∧ F n ≠ 0 := by
  rw [short_apply] at h
  split at h
  · exact ⟨‹_›,h⟩
  contradiction

set_option maxHeartbeats 1600000 in
theorem short_eq (h : n ≤ t) (F : AF) : short 0 t F n = F n := by
  by_cases u : n = 0
  · simp [u]
  exact ite_eq_left (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero u,h⟩)

set_option maxHeartbeats 1600000 in
theorem short_strip (s t Z : ℕ) (F : AF) :
    short s t (strip Z F) = strip Z (short s t F) := by
  ext n
  simp only [strip_value,short_apply]
  split_ifs <;> rfl

end
end R124.Paper.Ray.Slab
end

-- R124Port.SlabIdentity
section
namespace R124.Paper.Ray.Slab
open Finset Filter ArithmeticFunction Local
open Bad (tau tau_nn tau_ge tau_mono distance)
open scoped Topology Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
noncomputable section
variable {N H X Y Q p m n d k j l s r i c Z M U b t h : ℕ} {a : ℤ} {x y z ε C D : ℝ}
variable {I J : Finset ℕ} {K : ℕ → ℂ} {f g w : ℕ → ℝ} {R : Beam N a}
variable {F G P V : AF}

set_option maxHeartbeats 1600000 in
def signs (X : ℕ) : AF := short 0 X (moebius:AF)
set_option maxHeartbeats 1600000 in
def unitAF : AF := (ζ:AF)

set_option maxHeartbeats 1600000 in
theorem sign_apply (X n : ℕ) : signs X n =
    if n ∈ Ioc 0 X then ((moebius n:ℤ):ℝ) else 0 := by simp [signs,short_apply]
set_option maxHeartbeats 1600000 in
theorem zeta_apply (n : ℕ) : unitAF n = if n=0 then 0 else 1 := by
  simp [unitAF,ArithmeticFunction.zeta_apply]

set_option maxHeartbeats 1600000 in
theorem hb_eq (X : ℕ) : HBExpansion.M X = signs X := by
  ext n
  by_cases p : n = 0
  · simp [p]
  have y := Nat.pos_of_ne_zero p
  by_cases h : n ≤ X
  · rw [HBExpansion.M,HBExpansion.block_apply X _ y h,sign_apply,ite_eq_left (mem_Ioc.mpr ⟨y,h⟩)]
  rw [sign_apply,ite_eq_right (fun v => h (mem_Ioc.mp v).2),HBExpansion.M,HBExpansion.block]
  simp only [sum_apply,HBExpansion.atom_apply _ _ p]
  exact sum_eq_zero fun i m => ite_eq_right (fun (e : i = n) => h (e ▸ (mem_Icc.mp m).2))

set_option maxHeartbeats 1600000 in
def poly (A B C : AF) : AF :=
  (3:ℝ) • (A*C) - (3:ℝ) • (A*B*(A*C)) + (A*B)*(A*B)*(A*C)

set_option maxHeartbeats 1600000 in
theorem hb3 (v : n < X^3) : vonMangoldt n = poly (signs X) unitAF log n := by
  have h := HBExpansion.expansion X 3 n v
  rw [sum_Icc_succ_top (by decide : 1 ≤ 2+1),
    sum_Icc_succ_top (by decide : 1 ≤ 1+1),Icc_self,sum_singleton] at h
  change vonMangoldt n =
    (-1:ℝ)^(1-1:ℕ) * ((Nat.choose 3 1:ℕ):ℝ) * (((HBExpansion.M X*unitAF)^1*vonMangoldt) n)
    + (-1:ℝ)^(2-1:ℕ) * ((Nat.choose 3 2:ℕ):ℝ) * (((HBExpansion.M X*unitAF)^2*vonMangoldt) n)
    + (-1:ℝ)^(3-1:ℕ) * ((Nat.choose 3 3:ℕ):ℝ) * (((HBExpansion.M X*unitAF)^3*vonMangoldt) n) at h
  have u : unitAF * vonMangoldt = log := zeta_mul_vonMangoldt
  have m (B : AF) : (B*unitAF)^2*vonMangoldt = B*unitAF*(B*log) := by rw [←u];ring
  have t (B : AF) : (B*unitAF)^3*vonMangoldt = B*unitAF*(B*unitAF)*(B*log) := by rw [←u];ring
  rw [m,t,hb_eq,pow_one,mul_assoc (signs X) unitAF, u] at h
  rw [poly,add_apply,sub_apply,scale_apply,scale_apply]
  simp only [show Nat.choose 3 1 = 3 from rfl,show Nat.choose 3 2 = 3 from rfl,
    show Nat.choose 3 3 = 1 from rfl,Nat.cast_one,Nat.cast_ofNat] at h
  norm_num only [show 1-1 = (0:ℕ) by decide,show 2-1 = (1:ℕ) by decide,
    show 3-1 = (2:ℕ) by decide,pow_zero,pow_one,one_mul,mul_one,neg_mul,sq] at h
  linarith only [h]

set_option maxHeartbeats 1600000 in
theorem strip_poly (Z : ℕ) (A B C : AF) :
    strip Z (poly A B C) = poly (strip Z A) (strip Z B) (strip Z C) := by
  unfold poly
  simp_rw [←strip_mul,←strip_smul]
  ext n
  simp only [strip_value,add_apply,sub_apply]
  split <;> simp

set_option maxHeartbeats 1600000 in
theorem poly_at (v : n < X^3) (w : n ≤ t) (Z : ℕ) :
    strip Z vonMangoldt n =
      poly (strip Z (signs X)) (strip Z (short 0 t unitAF)) (strip Z (short 0 t log)) n := by
  rw [←strip_poly,strip_value,strip_value,hb3 v]
  suffices e : poly (signs X) unitAF log n = poly (signs X) (short 0 t unitAF) (short 0 t log) n by rw [e]
  have l (G : AF) {k : ℕ} (h : k ≤ n) :
      (signs X * G) k = (signs X * short 0 t G) k := by
    refine mul_local (fun _ _ => rfl) (fun d u => ?_)
    exact (short_eq ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp u).2)
      (Nat.mem_divisors.mp u).1).trans (h.trans w)) G).symm
  unfold poly
  simp only [add_apply,sub_apply,scale_apply]
  have y (d) (h : d ∈ n.divisors) := Nat.le_of_dvd (Nat.pos_of_ne_zero
    (Nat.mem_divisors.mp h).2) (Nat.mem_divisors.mp h).1
  rw [l log le_rfl,mul_local (F:=signs X*unitAF) (G:=signs X*log) (n:=n)
      (fun i h => l unitAF (y i h)) (fun i h => l log (y i h))]
  congr 1
  refine mul_local ?_ (fun i h => l log (y i h))
  intro d h
  refine mul_local ?_ ?_ <;> intro i u <;> apply l <;> apply le_trans _ (y d h) <;>
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp u).2) (Nat.mem_divisors.mp u).1

end
end R124.Paper.Ray.Slab
end
