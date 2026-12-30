module

public import Proofs.RowOrthogonal

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

open Matrix
variable {n i j k q : ℕ} {G : Groups n} {I J : Rows n} {X Y V Z : Mat n}
  {r u v a K : ℝ}

namespace Replacement
variable {a₁ b₁ : Fin n}

def penalty (n : ℕ) := overhead n + overhead n ^ 2

theorem penalty_pos (n : ℕ) : 0 < penalty n := by
  have := overhead_pos n
  unfold penalty;positivity

def quotient (G : Groups n) (X : Mat n) (i : ℕ) :=
  vol (G.q i) X / prefixVolume X (G.headRows i)

theorem quotient_pos (hX : X.det ≠ 0) (G : Groups n) (i : ℕ) :
    0 < quotient G X i := div_pos (vol_pos hX (G.q_le _)) (prefix_pos hX _)

theorem one_le_quotient (hX : X.det ≠ 0) (G : Groups n) (i : ℕ) :
    1 ≤ quotient G X i := (one_le_div (prefix_pos hX _)).mpr (prefix_le _ _)

theorem lower_norm (hg : G.valid) (hX : X.det ≠ 0) (hj : j < i) :
    ‖rect (lowerFactor G X) (G.part i) (G.part j)‖ ≤ overhead n * quotient G X j := by
  apply norm_bound _ (costs _ _).2.2 (quotient_pos hX G j).le
  intro a b
  have hb : b.val ∈ G.headRows j := Groups.mem_head.mpr (Groups.group_part b).le
  have ha : a.val ∉ G.headRows j := by simp [Groups.group_part a,hj.not_ge]
  change ‖lowerFactor G X a.val b.val‖ ≤ _
  rw [← factor_eq hg hX _ ⟨_,hb⟩ (Groups.group_part b)]
  exact (estimates hX ha _).1

theorem upper_norm (hg : G.valid) (hX : X.det ≠ 0) (hj : j < i) :
    ‖rect (lowerFactor G X)⁻¹ (G.part i) (G.part j)‖ ≤ overhead n * quotient G X (i-1) := by
  apply norm_bound _ (costs _ _).2.2 (quotient_pos hX G (i-1)).le
  intro a b
  have he := Groups.group_part a
  have hb : b.val ∈ G.before (G.group a.val) := by simp [Groups.group_part b,he,hj]
  have ha : a.val ∉ G.before (G.group a.val) := by simp
  change ‖(lowerFactor G X)⁻¹ a.val b.val‖ ≤ _
  rw [inv_entry hg hX a.val ⟨_,hb⟩,norm_neg]
  apply (estimates hX ha _).1.trans
  rw [he, quotient,Groups.q,Groups.headRows, Nat.sub_add_cancel (by omega : 1 ≤ i)]

theorem block_subset [Nonempty (G.part i)] (h : ∀ a ∈ G.part i, a ∈ I) (V : Mat n) :
    ‖block G V i‖ ≤ ‖rect V I I‖ := by
  let f : ↥(G.part i) → I := fun a => ⟨a.val,h a.val a.property⟩
  have hf : Function.Injective f := fun _ _ hh => Subtype.ext (congrArg (fun i : I => i.val) hh)
  rw [show block G V i = (rect V I I).submatrix f f by rfl]
  exact norm_minor (rect V I I) hf hf

theorem early_bound (hg : G.valid) (hV : G.diag V = V) (hv : V.det ≠ 0)
    (hi : i < G.count) (hj : j ≤ i) :
    ‖(block G V j)⁻¹‖ ≤ ‖(rect V (G.headRows i) (G.headRows i))⁻¹‖ := by
  let _ := hg.nonempty (hj.trans_lt hi)
  rw [Groups.block_inv hV hv,((G.head_stable i).invert hV hv).2]
  exact block_subset (fun a ha => Groups.mem_head.mpr ((Groups.mem_part.mp ha).trans_le hj)) _

theorem late_bound (hg : G.valid) (hi : i < G.count) (hj : j < i) (V : Mat n) :
    ‖block G V i‖ ≤ ‖rect V (G.tailRows j) (G.tailRows j)‖ := by
  let _ := hg.nonempty hi
  exact block_subset (fun a ha => Groups.mem_tail.mpr (hj.trans_eq (Groups.mem_part.mp ha).symm)) _

theorem scaled_block (hg : G.valid) (hV : G.diag V = V) (hv : V.det ≠ 0)
    (hi : i < G.count) (hj : j ≤ k) (hk : k < i) (h : ‖rect Z (G.part i) (G.part j)‖ ≤ K) :
    ‖block G V i * rect Z (G.part i) (G.part j) * (block G V j)⁻¹‖ ≤ K * G.ratio V k := by
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [Groups.ratio,← mul_assoc,mul_comm K]
  exact mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul (late_bound hg hi hk V) h (norm_nonneg _) (norm_nonneg _)))
    (early_bound hg hV hv (hk.trans hi) hj) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans h))

end Replacement
end Crossing

