module

public import Proofs.PivotUniform

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {τ B σ C₀ C₁ D R s r κ : ℝ} {I J : Rows n}
  {out inn S₀ : Side n} {Z X Y : Mat n} {v u z : Vec n}
open Real Matrix

namespace Groups
theorem valid.reached (hg : G.valid) (hj : j ≤ n) :
    G.reach j < G.count ∧ j ≤ G.q (G.reach j) :=
  Nat.sInf_mem (s := {i | i < G.count ∧ j ≤ G.q i}) ⟨G.last,hg.last_lt,by rwa [hg.q_last]⟩

theorem valid.reach_le (hg : G.valid) (hj : j ≤ n) : G.reach j ≤ G.last :=
  Nat.le_sub_one_of_lt (hg.reached hj).1

theorem below_reach (hi : i < G.count) (h : i < G.reach j) : G.q i < j :=
  lt_of_not_ge fun h' => h.not_ge (Nat.sInf_le (s := {i | i < G.count ∧ j ≤ G.q i}) ⟨hi,h'⟩)

@[simp] theorem before_zero (G : Groups n) : G.before 0 = ∅ := by ext;simp

theorem before_subset (G : Groups n) (i : ℕ) : G.before i ⊆ G.headRows i :=
  fun _ h => mem_head.mpr (mem_before.mp h).le

theorem valid.before_card_le (hg : G.valid) (hj : j ≤ n) :
    (G.before (G.reach j)).card ≤ j := by
  have hi := (hg.reached hj).1
  generalize he : G.reach j = i at *
  cases i with
  | zero => simp
  | succ i => exact (below_reach (Nat.lt_of_succ_lt hi) (show i < G.reach j by omega)).le
end Groups

theorem maximalRank.empty_left (Z : Mat n) (J : Rows n) (δ : ℝ) :
    maximalRank Z ∅ J δ := by
  simp only [maximalRank,Finset.card_empty,Nat.zero_le,ite_true]
  intro v
  rw [Subsingleton.elim v 0,norm_zero,mul_zero]
  exact norm_nonneg _

theorem maximalRank.empty_right (Z : Mat n) (I : Rows n) (δ : ℝ) :
    maximalRank Z I ∅ δ := by
  rcases I.eq_empty_or_nonempty with h|h
  · rw [h];exact empty_left _ _ _
  simp only [maximalRank,Finset.card_empty,not_le.mpr (Finset.card_pos.mpr h),ite_false]
  intro v
  rw [Subsingleton.elim v 0,norm_zero,mul_zero]
  exact norm_nonneg _

theorem allRectangles.extended (hr : allRectangles out inn Z δ) (hi : i < out.G.count)
    (hk : k < inn.G.count) :
    Pivot.tests (out.G.before i) (inn.G.before k) (out.G.headRows i) (inn.G.headRows k) δ Z := by
  have hI (i) (h : i < out.G.count) : maximalRank Z (out.G.before i) (inn.G.headRows k) δ := by
    cases i with
    | zero => rw [Groups.before_zero];exact maximalRank.empty_left _ _ _ 
    | succ i => exact hr i (Nat.lt_of_succ_lt h) k hk
  refine ⟨?_,?_,hI i hi,hr i hi k hk⟩
  · cases k with
    | zero => rw [Groups.before_zero];exact maximalRank.empty_right _ _ _
    | succ k =>
      cases i with
      | zero => rw [Groups.before_zero];exact maximalRank.empty_left _ _ _
      | succ i => exact hr i (Nat.lt_of_succ_lt hi) k (Nat.lt_of_succ_lt hk)
  cases k with
  | zero => rw [Groups.before_zero];exact maximalRank.empty_right _ _ _
  | succ k => exact hr i hi k (Nat.lt_of_succ_lt hk)

namespace Side
theorem leading_eq (out : Side n) (hj : j ≤ n) :
    out.leading j = ∑ i : Fin j, out.a (out.G.group (Fin.castLE hj i)) := by
  rw [leading,← Finset.sum_filter]
  refine Finset.sum_bij (fun (i : Fin n) h => (⟨i.val, (Finset.mem_filter.mp h).2⟩ : Fin j))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb he
    exact Fin.ext (congrArg (Fin.val (n := j)) he)
  · intro i _
    exact ⟨Fin.castLE hj i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩,rfl⟩

theorem valid.weight_le (ho : out.valid ε τ B) (hj : j ≤ n) (I : Index n j) :
    out.weight I ≤ out.leading j := by
  rw [weight,leading_eq out hj]
  exact Finset.sum_le_sum fun i _ => ho.2.1 (ho.1.group_lt _) (ho.1.group_lt _)
    (ho.1.mono (index_val_le I i))

theorem entry_prefix (ho : G.valid) (hj : j ≤ n) (H : Index n j)
    (hp : G.before (G.reach j) ⊆ indexSet H) (i : Fin j)
    (h : G.group (Fin.castLE hj i) < G.reach j) : H i = Fin.castLE hj i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (hp (Groups.mem_before.mpr h))
    have hki : k ≤ i := (index_val_le H k).trans_eq (congrArg Fin.val hk)
    rcases hki.eq_or_lt with rfl|hlt
    · exact hk
    have he := ih k hlt ((ho.mono (show Fin.castLE hj k ≤ Fin.castLE hj i from hlt.le)).trans_lt h)
    exact False.elim (hlt.ne (Fin.ext (congrArg (Fin.val (n := n)) (he.symm.trans hk))))

theorem weight_eq (ho : out.G.valid) (hj : j ≤ n) (H : Index n j)
    (hp : out.G.before (out.G.reach j) ⊆ indexSet H)
    (hq : indexSet H ⊆ out.G.headRows (out.G.reach j)) :
    out.weight H = out.leading j := by
  rw [weight,leading_eq out hj]
  refine Finset.sum_congr rfl fun i _ => congrArg out.a ?_
  have hi : Fin.castLE hj i ≤ H i := index_val_le H i
  by_cases h : out.G.group (Fin.castLE hj i) < out.G.reach j
  · rw [entry_prefix ho hj H hp i h]
  exact le_antisymm ((Groups.mem_head.mp (hq (index_mem H i))).trans (le_of_not_gt h)) (ho.mono hi)

end Side
end Crossing

