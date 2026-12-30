module

public import Proofs.PolynomialCoordinates

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {P F : Mesh} {p : ℕ → ℕ} {A Q Y : Path n} {X Z : Mat n}
  {v : Vec n} {a b t x y l h ε r s M L K H B C D R : ℝ}
open Real Matrix

theorem pieceCost_nonneg (P : Mesh) (p : ℕ → ℕ) : 0 ≤ pieceCost P p :=
  Finset.sum_nonneg fun _ _ => by positivity

namespace Algebraic

def cutSet (P : Mesh) : Finset ℝ := (Finset.range (P.cells+1)).image P.cut

theorem cut_card (P : Mesh) (p : ℕ → ℕ) :
    ((cutSet P).card:ℝ) ≤ 1 + pieceCost P p := by
  have hc : (cutSet P).card ≤ P.cells+1 :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  have hs : (P.cells:ℝ) ≤ pieceCost P p := by
    simpa [pieceCost] using (Finset.sum_le_sum (s := Finset.range P.cells)
      (f := fun _ => (1:ℝ)) (g := fun i => 1+(p i:ℝ)) (fun _ _ => by simp))
  have : ((cutSet P).card:ℝ) ≤ P.cells+1 := by exact_mod_cast hc
  linarith

theorem same_piece (hP : P.onInterval a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc x b)
    (hne : ∀ t ∈ cutSet P, t ∉ Icc x y) :
    ∃ i < P.cells, P.cut i < x ∧ y < P.cut (i+1) := by
  have he (i) (hi : i ≤ P.cells) : P.cut i ∉ Icc x y :=
    hne _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩)
  suffices h : ∀ j ≤ P.cells, x ≤ P.cut j →
      ∃ i < P.cells, P.cut i < x ∧ y < P.cut (i+1) by
    exact h P.cells le_rfl (by rw [hP.2.1];exact hx.2)
  intro j hj ht
  induction j with
  | zero => exact (he 0 hj ⟨ht,(hP.1.le.trans hx.1).trans hy.1⟩).elim
  | succ j ih =>
    rcases lt_or_ge (P.cut j) x with hh|hh
    · exact ⟨j,hj,hh,lt_of_not_ge fun h => he _ hj ⟨ht,h⟩⟩
    exact ih (Nat.le_of_succ_le hj) hh

def hits (S : Finset ℝ) (x y : ℝ) := ∃ t ∈ S, t ∈ Icc x y

theorem test_root {f : ℝ → ℝ} (hP : P.onInterval a b) (d : ℕ)
    (hf : ∀ i < P.cells, realPoly (d*p i) (P.cut i) (P.cut (i+1)) f) :
    ∃ S : Finset ℝ, (S.card:ℝ) ≤ (1+d:ℝ)*(1+pieceCost P p) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc x b, ¬hits S x y →
        ((f x = 0 ↔ f y = 0) ∧ (0 < f x ↔ 0 < f y)) := by
  classical
  choose! q hq he using hf
  let I := Finset.range P.cells
  let R := fun i => (q i).roots.toFinset
  refine ⟨cutSet P ∪ I.biUnion R,?_,?_⟩
  · have hc : ((I.biUnion R).card:ℝ) ≤ (d:ℝ)*pieceCost P p := by
      apply le_trans (Nat.cast_le.mpr (Finset.card_biUnion_le (s := I) (t := R)))
      rw [Nat.cast_sum,pieceCost,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hh : (R i).card ≤ d*p i := (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans (hq i (Finset.mem_range.mp hi)))
      apply le_trans (Nat.cast_le.mpr hh)
      rw [Nat.cast_mul]
      gcongr
      simp
    apply le_trans (Nat.cast_le.mpr (Finset.card_union_le _ _))
    rw [Nat.cast_add]
    linarith [cut_card P p,show 0 ≤ (d:ℝ) by positivity]
  intro x hx y hy hbad
  obtain ⟨i,hi,hu,hv⟩ := same_piece hP hx hy (fun t ht hm =>
    hbad ⟨t,Finset.mem_union_left _ ht,hm⟩)
  have ha : x ∈ Ioo (P.cut i) (P.cut (i+1)) := ⟨hu,hy.1.trans_lt hv⟩
  have hb : y ∈ Ioo (P.cut i) (P.cut (i+1)) := ⟨hu.trans_le hy.1,hv⟩
  rw [he _ hi x ha,he _ hi y hb]
  by_cases hz : q i = 0
  · simp [hz]
  have hn (t) (ht : t ∈ Icc x y) : (q i).eval t ≠ 0 := by
    intro ht'
    apply hbad
    exact ⟨t,Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_range.mpr hi,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hz).mpr ht')⟩),ht⟩
  have hh : (0:ℝ) ∉ (fun t => (q i).eval t) '' Icc x y :=
    fun ⟨t,ht,h⟩ => hn t ht h
  refine ⟨iff_of_false (hn x (left_mem_Icc.mpr hy.1)) (hn y (right_mem_Icc.mpr hy.1)),?_⟩
  constructor
  · intro h
    exact lt_of_not_ge fun h' => hh (intermediate_value_Icc' hy.1 (q i).continuous.continuousOn
      ⟨h',h.le⟩)
  intro h
  exact lt_of_not_ge fun h' => hh (intermediate_value_Icc hy.1 (q i).continuous.continuousOn
    ⟨h',h.le⟩)

end Algebraic
end Crossing
