module

public import Proofs.RectRank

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

namespace Pivot
variable {U W H : Rows n}

theorem rank_flip (Z : Mat n) (I J : Rows n) :
    (rect Zᵀ J I).rank = (rect Z I J).rank := Matrix.rank_transpose (rect Z I J)

theorem rank_mono (Z : Mat n) (h : I ⊆ U) (k : J ⊆ W) :
    (rect Z I J).rank ≤ (rect Z U W).rank :=
  Matrix.rank_submatrix_le (rect Z U W) (fun i : I => (⟨i.val,h i.property⟩ : U))
    (fun j : J => (⟨j.val,k j.property⟩ : W))

def columns (Z : Mat n) (I J : Rows n) := Submodule.span ℂ (Set.range (rect Z I J).col)

theorem dim (Z : Mat n) (I J : Rows n) :
    Module.finrank ℂ (columns Z I J) = (rect Z I J).rank :=
  (Matrix.rank_eq_finrank_span_cols _).symm

theorem mem (Z : Mat n) (I : Rows n) {l : Fin n} (h : l ∈ J) :
    (fun i : I => Z i.val l) ∈ columns Z I J :=
  Submodule.subset_span ⟨⟨l,h⟩,rfl⟩

theorem cols_mono (Z : Mat n) (I : Rows n) (h : J ⊆ W) : columns Z I J ≤ columns Z I W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact mem Z I (h j.property)

theorem extend_one (h : (rect Z I J).rank < (rect Z I W).rank) :
    ∃ l ∈ W, l ∉ J ∧ (rect Z I J).rank < (rect Z I (insert l J)).rank := by
  obtain ⟨l,hl,hn⟩ : ∃ l ∈ W, (fun i : I => Z i.val l) ∉ columns Z I J := by
    by_contra! hk
    have ht : columns Z I W ≤ columns Z I J := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact hk k.val k.property
    rw [← dim,← dim Z I W] at h
    exact h.not_ge (Submodule.finrank_mono ht)
  refine ⟨l,hl,fun hj => hn (mem Z I hj),?_⟩
  rw [← dim,← dim Z I (insert l J)]
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_not_ge (cols_mono Z I (Finset.subset_insert _ _))
    fun h' => hn (h' (mem Z I (Finset.mem_insert_self _ _)))

theorem extend_cols (hw : J ⊆ W) (hj : J.card ≤ j)
    (hs : J.card ≤ (rect Z I J).rank) (hf : j ≤ (rect Z I W).rank) :
    ∃ H : Rows n, J ⊆ H ∧ H ⊆ W ∧ H.card = j ∧ j ≤ (rect Z I H).rank := by
  induction j, hj using Nat.le_induction with
  | base => exact ⟨J,Finset.Subset.refl _,hw,rfl,hs⟩
  | succ j hj ih =>
    obtain ⟨H,h₁,h₂,h₃,h₄⟩ := ih (Nat.le_of_succ_le hf)
    have hb := Matrix.rank_le_card_width (rect Z I H)
    rw [Fintype.card_coe,h₃] at hb
    obtain ⟨l,hl,h',h''⟩ := extend_one (lt_of_le_of_lt hb hf)
    exact ⟨insert l H,h₁.trans (Finset.subset_insert ..),Finset.insert_subset hl h₂,
      by rw [Finset.card_insert_of_notMem h',h₃],lt_of_le_of_lt h₄ h''⟩

def bracket (Z : Mat n) (I J U W : Rows n) (j : ℕ) :=
  ∃ H K : Rows n, I ⊆ H ∧ H ⊆ U ∧ H.card = j ∧ J ⊆ K ∧ K ⊆ W ∧ K.card = j ∧
    j ≤ (rect Z H K).rank

theorem build (hi : I ⊆ U) (hj : J ⊆ W) (hu : I.card ≤ j) (hw : J.card ≤ j)
    (h₀ : I.card ≤ (rect Z I J).rank) (h₁ : J.card ≤ (rect Z U J).rank)
    (hf : j ≤ (rect Z U W).rank) : bracket Z I J U W j := by
  obtain ⟨K,hk,hk',hk'',hr⟩ := extend_cols hj hw h₁ hf
  have ht := h₀.trans (rank_mono Z (Finset.Subset.refl _) hk)
  rw [← rank_flip] at ht hr
  obtain ⟨H,hh,hh',hh'',hr'⟩ := extend_cols hi hu ht hr
  exact ⟨H,K,hh,hh',hh'',hk,hk',hk'',by rwa [rank_flip] at hr'⟩

theorem full (hi : I ⊆ U) (hj : J ⊆ W) (hu : I.card ≤ j) (hw : J.card ≤ j)
    (h₀ : min I.card J.card ≤ (rect Z I J).rank)
    (h₁ : J.card ≤ (rect Z U J).rank) (h₂ : I.card ≤ (rect Z I W).rank)
    (hf : j ≤ (rect Z U W).rank) : bracket Z I J U W j := by
  rcases le_total I.card J.card with h|h
  · rw [min_eq_left h] at h₀
    exact build hi hj hu hw h₀ h₁ hf
  rw [min_eq_right h,← rank_flip] at h₀
  rw [← rank_flip] at h₂ hf
  obtain ⟨K,H,hk,hk',hk'',hh,hh',hh'',hr⟩ := build hj hi hw hu h₀ h₂ hf
  exact ⟨H,K,hh,hh',hh'',hk,hk',hk'',by rwa [rank_flip] at hr⟩

theorem index_det (hr : j ≤ (rect Z I J).rank) (hi : I.card = j) (hj : J.card = j) :
    wedge j Z (I.orderEmbOfFin hi) (J.orderEmbOfFin hj) ≠ 0 := by
  have ht := (rect Z I J).rank_submatrix (I.orderIsoOfFin hi).toEquiv (J.orderIsoOfFin hj).toEquiv
  apply det_of_rank (X := (rect Z I J).submatrix
    (I.orderIsoOfFin hi).toEquiv (J.orderIsoOfFin hj).toEquiv)
  rw [ht,Fintype.card_fin]
  exact le_antisymm ((Matrix.rank_le_card_width _).trans_eq (by rw [Fintype.card_coe,hj])) hr

end Pivot
end Crossing

