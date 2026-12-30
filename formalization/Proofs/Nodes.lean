module

public import Proofs.Adjugate
public import Proofs.Sigma

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Adapt
variable {n m : ℕ} {B Y : Mat n} {z rootsB : Fin n → ℂ} {η ρ M K : ℝ}

def spread (n : ℕ) : ℝ := 1 + n + 2*Fintype.card (Fin n × Fin n)
theorem spread_pos (n : ℕ) : 0 < spread n := by unfold spread; positivity

structure Nodes (B : Mat n) (η : ℝ) where
  roots : Fin n → ℂ
  points : Fin n → ℂ
  lab : labels B roots
  close : ∀ i, ‖points i - roots i‖ ≤ spread n * η
  away : ∀ i, Crossing.away B (points i) η
  sep : ∀ i j, i ≠ j → η ≤ ‖points i - points j‖

theorem nodes_exist (B : Mat n) (hη : 0 < η) : Nonempty (Nodes B η) := by
  obtain ⟨u,hu,ho⟩ := ordered_labels B
  let d := fun q : Fin n × Fin n => (u q.1).re - q.1.val*η - (u q.2).re
  let R := 2*η*Fintype.card (Fin n × Fin n)
  obtain ⟨t,ht,ha⟩ : ∃ t ∈ Icc 0 R, ∀ q, η ≤ |t-d q| := by
    by_contra! h
    exact (lt_irrefl R) (interval_cover_bound d hη h)
  let w := fun i : Fin n => u i - ((i.val*η + t : ℝ) : ℂ)
  have hw : ∀ i j, i < j → η ≤ ‖w i - w j‖ := by
    intro i j hij
    have h1 : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have h2 : (u j).re ≤ (u i).re := ho hij.le
    apply le_trans _ (Complex.re_le_norm _)
    simp only [w,Complex.sub_re, Complex.ofReal_re]
    linarith [mul_le_mul_of_nonneg_right h1 hη.le]
  refine ⟨⟨u,w,hu,?_,?_,?_⟩⟩
  · intro i
    have hi : (i.val:ℝ) ≤ n := by exact_mod_cast i.isLt.le
    have ht0 := ht.1
    rw [show w i - u i = -((i.val*η + t : ℝ):ℂ) by unfold w; abel, norm_neg,
      Complex.norm_of_nonneg (by positivity), spread]
    have ht1 : t ≤ 2*η*Fintype.card (Fin n × Fin n) := ht.2
    linarith [mul_le_mul_of_nonneg_right hi hη.le]
  · intro i y hy
    rw [← hu] at hy
    obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hy
    apply le_trans _ (Complex.abs_re_le_norm _)
    rw [show (w i - u k).re = -(t-d (i,k)) by simp [w,d]; ring,abs_neg]
    exact ha (i,k)
  · intro i k h
    rcases h.lt_or_gt with hk|hk
    · exact hw i k hk
    · rw [norm_sub_rev]; exact hw k i hk

namespace Nodes

variable (D : Nodes B η)

theorem inj (hη : 0 < η) : Function.Injective D.points := by
  intro i k h
  by_contra hne
  have hs := D.sep i k hne
  rw [h,sub_self,norm_zero] at hs
  exact hη.not_ge hs

theorem det_ne (hη : 0 < η) (i : Fin n) : (pencil B (D.points i)).det ≠ 0 :=
  det_ne_of_away hη (D.away i)

theorem node_bound (hB : ‖B‖ ≤ M) (hη : η ≤ 1) (i : Fin n) : ‖D.points i‖ ≤ M + spread n :=
  (norm_le_norm_sub_add _ (D.roots i)).trans (by
    rw [add_comm M]
    exact add_le_add ((D.close i).trans (mul_le_of_le_one_right (spread_pos n).le hη))
      ((norm_root_le (D.lab.mem i)).trans hB))

theorem drop_ne (hη : 0 < η) (i : Fin n) : dropProd D.points i (D.points i) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  exact sub_ne_zero.mpr (D.inj hη |>.ne (Finset.mem_erase.mp hk).1.symm)

end Nodes


theorem product_bound {w : ℂ} (i : Fin n) (z v : Fin n → ℂ) (_hK : 0 ≤ K)
    (h : ∀ k, k ≠ i → ‖w-z k‖ ≤ K*‖w-v k‖) :
    ‖dropProd z i w‖ ≤ K^(n-1) * ‖dropProd v i w‖ := by
  simp only [dropProd,norm_prod]
  calc
    _ ≤ ∏ k ∈ Finset.univ.erase i, (K*‖w-v k‖) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k hk => h k (Finset.mem_erase.mp hk).1)
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem
      (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]

theorem det_drop (hl : labels B z) (w : ℂ) (i : Fin n) :
    ‖(pencil B w).det‖ = ‖w-z i‖ * ‖dropProd z i w‖ := by
  rw [pencil,labels_iff_det.mp hl,← norm_mul,dropProd]
  exact congrArg norm (Finset.mul_prod_erase Finset.univ (fun k => w-z k) (Finset.mem_univ i)).symm

def weightBound (n : ℕ) : ℝ := spread n * (1+spread n)^(n-1)
theorem weightBound_pos (n : ℕ) : 0 < weightBound n := by
  have := spread_pos n
  unfold weightBound
  positivity

namespace Nodes
variable (D : Nodes B η)

theorem det_bound (hη : 0 < η) (i : Fin n) :
    ‖(pencil B (D.points i)).det‖ ≤
      weightBound n * η * ‖dropProd D.points i (D.points i)‖ := by
  have hs := spread_pos n
  have h := product_bound (w := D.points i) i D.roots D.points
    (show 0 ≤ 1+spread n by positivity) (by
      intro k hk
      apply (norm_sub_le_norm_sub_add_norm_sub _ (D.points k) _).trans
      linarith [D.close k,mul_le_mul_of_nonneg_left (D.sep i k hk.symm) hs.le])
  rw [det_drop D.lab _ i]
  exact (mul_le_mul (D.close i) h (norm_nonneg _) (by positivity)).trans_eq
    (by unfold weightBound; ring)

theorem compare_drop {w : ℂ} (hp : paired B Y (K*η)) (hK : 0 ≤ K)
    (hw : Crossing.away Y w η) (i : Fin n) :
    η * ‖dropProd D.points i w‖ ≤
      (1 + spread n + K)^(n-1) * ‖(pencil Y w).det‖ := by
  obtain ⟨v,hv,hc⟩ := hp.align D.lab
  have hs := spread_pos n
  have h := product_bound (w := w) i D.points v (show 0 ≤ 1+spread n+K by positivity)
    (by
      intro k _
      have hw' := hw _ (hv.mem k)
      have h1 := norm_sub_le_norm_sub_add_norm_sub w (v k) (D.points k)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (D.points k) (D.roots k) (v k)
      rw [norm_sub_rev (v k)] at h1
      linarith [D.close k,hc k,mul_le_mul_of_nonneg_left hw' hs.le,
        mul_le_mul_of_nonneg_left hw' hK])
  rw [det_drop hv w i, mul_left_comm]
  exact mul_le_mul (hw _ (hv.mem i)) h (norm_nonneg _) (norm_nonneg _)

def weight (i : Fin n) : ℂ :=
  (dropProd D.points i (D.points i))⁻¹ * ((pencil B (D.points i)).det/(η:ℂ))

theorem weight_le (hη : 0 < η) (i : Fin n) : ‖D.weight i‖ ≤ weightBound n := by
  rw [weight,norm_mul,norm_inv,norm_div,Complex.norm_of_nonneg hη.le,
    ← div_eq_inv_mul,div_le_iff₀ (norm_pos_iff.mpr (D.drop_ne hη i)),div_le_iff₀ hη,
    mul_right_comm]
  exact D.det_bound hη i

theorem reconstruct (hη : 0 < η) :
    (1 : Mat n) = ∑ i, D.weight i • slot B B η (D.points i) := by
  rw [adj_identity B (D.inj hη)]
  apply Finset.sum_congr rfl
  intro i _
  rw [adj_from_slot hη (D.det_ne hη i),smul_smul]
  rfl

end Nodes
end Adapt
end Crossing
