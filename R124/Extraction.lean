import R124.Moments

/-!
The final counting implication, for rational scores. The input says how each
positive score was formed, rather than assuming that its shift is already rich.
The list of pairs for a sample is required to be free of repetitions.
-/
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

/-- A/B plays the role of a rational lower bound for N/(log N)^2. -/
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

/-- The finite, quantitative implication with the constants in the article.
    All bounds, the sampling model and the sixfold multiplicity limit are inputs. -/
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

#print axioms R124.manyShifts
#print axioms R124.representsOfRich
end R124
