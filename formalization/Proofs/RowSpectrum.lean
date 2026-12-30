module

public import Proofs.Singular
public import Proofs.BlockPack

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

open Matrix
variable {n i j k q : ℕ} {G : Groups n} {I J : Rows n} {X Y V Z : Mat n}
  {r u v a K : ℝ}

section Rectangular

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {A : Matrix ι κ ℂ}

omit [DecidableEq κ] in
theorem rowSV_card (A : Matrix ι κ ℂ) : (rowSV A).card = Fintype.card ι := by
  rw [rowSV,Multiset.card_map,← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    Matrix.charpoly_natDegree_eq_dim]

theorem rowSV_witness (h : u ∈ rowSV A) :
    ∃ w : Vect ι, 0 < ‖w‖ ∧ ‖act Aᴴ w‖ = u * ‖w‖ := by
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp h
  have hh : (z • (1 : Matrix ι ι ℂ) - A*Aᴴ).det = 0 := by
    rw [Matrix.smul_one_eq_diagonal,← Matrix.scalar_apply,← Matrix.eval_charpoly]
    exact (Polynomial.mem_roots (A*Aᴴ).charpoly_monic.ne_zero).mp hz
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hh
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at he
  let w := WithLp.toLp 2 v
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr fun h =>
    hv (congrArg (fun y : Vect ι => y.ofLp) h)
  have he' : act A (act Aᴴ w) = z • w := by
    rw [← act_mul]
    exact congrArg (WithLp.toLp 2) he.symm
  have hh' : inner ℂ (act Aᴴ w) (act Aᴴ w) = z * inner ℂ w w := by
    change inner ℂ (Matrix.toEuclideanLin Aᴴ w) (act Aᴴ w) = _
    conv_lhs => lhs;rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [LinearMap.adjoint_inner_left]
    change inner ℂ w (act A (act Aᴴ w)) = _
    rw [he',inner_smul_right]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hh'
  have hr : ‖act Aᴴ w‖^2 = z.re * ‖w‖^2 := by
    simpa [← Complex.ofReal_pow] using congrArg Complex.re hh'
  refine ⟨w,hw,?_⟩
  have hnn : 0 ≤ z.re := nonneg_of_mul_nonneg_left (hr ▸ sq_nonneg _) (by positivity : 0 < ‖w‖^2)
  rw [← Real.sqrt_sq (norm_nonneg (act Aᴴ w)),hr,Real.sqrt_mul hnn,Real.sqrt_sq hw.le]

theorem rowSV_le (h : u ∈ rowSV A) : u ≤ ‖A‖ := by
  obtain ⟨w,hw,he⟩ := rowSV_witness h
  apply le_of_mul_le_mul_right _ hw
  rw [←he,← Matrix.l2_opNorm_conjTranspose A]
  exact norm_act_le _ _

theorem rowSV_lower {B : Matrix κ ι ℂ} (h : u ∈ rowSV A) (hab : A*B = 1) :
    1 ≤ ‖B‖ * u := by
  obtain ⟨w,hw,he⟩ := rowSV_witness h
  have hl := norm_act_le Bᴴ (act Aᴴ w)
  rw [←act_mul,← Matrix.conjTranspose_mul,hab,Matrix.conjTranspose_one,act_one,
    Matrix.l2_opNorm_conjTranspose,he] at hl
  apply le_of_mul_le_mul_right _ hw
  rw [one_mul,mul_assoc]
  exact hl

theorem rowSV_pos {B : Matrix κ ι ℂ} (h : u ∈ rowSV A) (hab : A*B = 1) :
    0 < u := pos_of_mul_pos_right (zero_lt_one.trans_le (rowSV_lower h hab)) (norm_nonneg _)

end Rectangular

theorem rowSV_sorted (X : Mat n) :
    (rowSV X).sort (· ≥ ·) = (List.range n).map (sv X) := by
  apply List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁)
    (Multiset.pairwise_sort ..)
  · exact List.pairwise_lt_range.map _ fun _ _ h =>
      (Matrix.toEuclideanLin X).singularValues_antitone h.le
  · apply Multiset.coe_eq_coe.mp
    rw [Multiset.sort_eq,rowSV_eq,← Multiset.map_coe,Multiset.coe_range]
    rfl


theorem volume_sorted (X : Mat n) (hq : q ≤ n) :
    vol q X = (((rowSV X).sort (· ≥ ·)).take q).prod := by
  rw [rowSV_sorted, ← List.map_take,List.take_range,min_eq_left hq,vol_product _ hq,
    ← List.prod_toFinset _ List.nodup_range]
  rw [List.toFinset_range]

theorem volume_split {s t : Multiset ℝ} (he : rowSV X = s + t)
    (hl : s.card = q) (h : ∀ a ∈ s, ∀ b ∈ t, b ≤ a) : vol q X = s.prod := by
  have hq : q ≤ n := by
    have hc := rowSV_card X
    rw [Fintype.card_fin,he, Multiset.card_add,hl] at hc
    omega
  have hs : (s+t).sort (· ≥ ·) = s.sort (· ≥ ·) ++ t.sort (· ≥ ·) := by
    apply List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁)
      (Multiset.pairwise_sort ..)
    · exact List.pairwise_append.mpr ⟨Multiset.pairwise_sort .., Multiset.pairwise_sort ..,
        fun a ha b hb => h a ((Multiset.mem_sort _).mp ha) b ((Multiset.mem_sort _).mp hb)⟩
    apply Multiset.coe_eq_coe.mp
    rw [Multiset.sort_eq,← Multiset.coe_add,Multiset.sort_eq,Multiset.sort_eq]
  rw [volume_sorted X hq,he,hs,← hl]
  have hlen := Multiset.length_sort (s := s) (· ≥ ·)
  rw [List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le,← Multiset.prod_coe,
    Multiset.sort_eq]

theorem rowSV_prod (X : Mat n) : (rowSV X).prod = ‖X.det‖ := by
  rw [rowSV_eq, Finset.prod_map_val,← vol_product _ le_rfl,vol_top]

theorem reindex_values {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (B : Matrix ι ι ℂ) :
    rowSV (Matrix.reindex e e B) = rowSV B := by
  rw [rowSV,rowSV, reindex_apply,conjTranspose_submatrix,submatrix_mul_equiv]
  exact congrArg (fun p : Polynomial ℂ => p.roots.map (fun z => Real.sqrt z.re))
    (Matrix.charpoly_reindex e (B * Bᴴ))

theorem rect_prod (X : Mat n) (I : Rows n) :
    (rowSV (rect X I I)).prod = ‖(rect X I I).det‖ := by
  rw [← det_takeMat,← rowSV_prod]
  exact congrArg Multiset.prod (reindex_values I.equivFin (rect X I I)).symm

end Crossing

