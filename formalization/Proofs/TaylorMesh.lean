module

public import Proofs.TaylorOscillation

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {P F : Mesh} {p : ℕ → ℕ} {A Q Y : Path n} {X Z : Mat n}
  {v : Vec n} {a b t x y l h ε r s M L K H B C D R : ℝ}
open Real Matrix
namespace Frozen
variable {β τ d δ ω c L₀ : ℝ}

theorem cell_unique (hp : P.onInterval a b)
    (hi : i < P.cells) (hj : j < P.cells)
    (h₁ : x ∈ Ioo (P.cut i) (P.cut (i+1))) (h₂ : x ∈ Ioo (P.cut j) (P.cut (j+1))) :
    i = j := by
  have h (u v) (hu : u < P.cells) (hv : v < P.cells) (h : u < v) :
      P.cut (u+1) ≤ P.cut v := hp.cut_mono ⟨Nat.zero_le _,hu⟩ ⟨Nat.zero_le _,hv.le⟩ h
  rcases lt_trichotomy i j with H|H|H
  · exact (not_lt.mpr (h i j hi hj H) (h₂.1.trans h₁.2)).elim
  · exact H
  exact (not_lt.mpr (h j i hj hi H) (h₁.1.trans h₂.2)).elim

theorem interpolate (hp : P.onInterval a b) (hh : 0 ≤ h) (k : ℕ)
    (hc : ∀ i < P.cells, ∀ x ∈ Ioo (P.cut i) (P.cut (i+1)),
      ‖A x - taylorWithinEval A k (Icc a b) (P.cut i) x‖ ≤ h) :
    ∃ Q : Path n, pieces P (fun _ => k) Q a b ∧ ∀ x ∈ Icc a b, ‖Q x - A x‖ ≤ h := by
  classical
  let cell (x : ℝ) (i : ℕ) := i < P.cells ∧ x ∈ Ioo (P.cut i) (P.cut (i+1))
  let Q : Path n := fun x => if H : ∃ i, cell x i then
      taylorWithinEval A k (Icc a b) (P.cut H.choose) x else A x
  have he (x i) (hi : cell x i) : Q x = taylorWithinEval A k (Icc a b) (P.cut i) x := by
    have hh : ∃ i, cell x i := ⟨i,hi⟩
    rw [show Q x = _ from dite_eq_left hh,cell_unique hp hh.choose_spec.1 hi.1 hh.choose_spec.2 hi.2]
  refine ⟨Q,⟨hp,?_⟩,?_⟩
  · intro i hi u v
    obtain ⟨q,hq,he'⟩ := taylor_poly A k a b (P.cut i) (P.cut i) (P.cut (i+1)) u v
    exact ⟨q,hq,fun x hx => by rw [he x i ⟨hi,hx⟩];exact he' x hx⟩
  intro x _
  by_cases H : ∃ i, cell x i
  · obtain ⟨i,hi⟩ := H
    rw [he _ _ hi,norm_sub_rev]
    exact hc i hi.1 x hi.2
  simpa [Q,H] using hh

theorem approximate (hab : a ≤ b) (hδ : 0 < δ) (hC : 0 ≤ C) (hh : 0 ≤ h)
    (ha : ContDiffOn ℝ k A (Icc a b))
    (ho : ∀ t ∈ Icc a b, ∀ y ∈ Icc t b, y-t ≤ δ →
      ‖iteratedDerivWithin k A (Icc a b) y - iteratedDerivWithin k A (Icc a b) t‖ ≤ C)
    (hr : C*δ^k/(k.factorial:ℝ) ≤ h) :
    ∃ P : Mesh, ∃ Q : Path n, pieces P (fun _ => k) Q a b ∧
      (∀ x ∈ Icc a b, ‖Q x - A x‖ ≤ h) ∧ pieceCost P (fun _ => k) ≤ ((b-a)/δ+1)*(1+k) := by
  obtain ⟨hp,hf,hm⟩ := Mesh.grid_spec hab hδ
  let P := Mesh.grid a b δ
  have he (i) (hi : i < P.cells) (x) (hx : x ∈ Ioo (P.cut i) (P.cut (i+1))) :
      ‖A x - taylorWithinEval A k (Icc a b) (P.cut i) x‖ ≤ h := by
    have ht := hp.cut_mem hi.le
    have hx' := hp.cell_sub hi (Ioo_subset_Icc_self hx)
    have hd := (sub_le_sub_right hx.2.le _).trans (hf i hi)
    have h₁ := taylor_oscillation ha ht ⟨hx.1.le,hx'.2⟩ (fun u hu =>
      ho _ ht _ ⟨hu.1,hu.2.trans hx'.2⟩ ((sub_le_sub_right hu.2 _).trans hd))
    exact h₁.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hx.1.le) hd _) hC) (by positivity)).trans hr)
  obtain ⟨Q,hq,hh'⟩ := interpolate hp hh k he
  refine ⟨P,Q,hq,hh',?_⟩
  rw [pieceCost,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

end Frozen
end Crossing
