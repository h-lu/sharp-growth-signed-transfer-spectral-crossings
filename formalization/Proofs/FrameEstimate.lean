module

public import Proofs.FramePropagation

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {P F : Mesh} {p : ℕ → ℕ} {A Q Y : Path n} {X Z : Mat n}
  {v : Vec n} {a b t x y l h ε r s M L K H B C D R : ℝ}
open Real Matrix

namespace Algebraic

theorem scale_prefactor (he : 0 < ε) (hR : 1 ≤ R) (hh : 0 ≤ h)
    (hk : 0 ≤ K) (hr : 0 ≤ r)
    (hb : x-t ≤ L) (hs : 0 ≤ s)
    (h₁ : K * exp (L*r + D) ≤ C) (h₂ : D ≤ C) (h₃ : L*r ≤ C) (y : ℝ) :
    exp (-y/ε) * (K * exp ((y + (x-t)*(r * (R*h+ε)))/ε + D*(1+s))) ≤
      C * exp (C*s+C*R*h/ε) := by
  have h₀ := zero_le_one.trans hR
  calc
    _ = K * exp ((x-t)*r + D + (D*s+(x-t)*r*R*h/ε)) := by
      rw [mul_left_comm,← exp_add]
      congr 2
      field_simp
      ring
    _ ≤ K * exp (L*r + D + (C*s+C*R*h/ε)) := by
      have hx := (mul_le_mul_of_nonneg_right hb hr).trans h₃
      gcongr
    _ ≤ _ := by rw [exp_add,← mul_assoc];gcongr

theorem all_variations [NeZero n] (hH : 1 ≤ H) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j ≤ n, ∀ (P : Mesh) (p : ℕ → ℕ) (Q : Path n) (a b : ℝ),
      pieces P p Q a b → ∃ Y : Path n, (∀ x, optimal H j (Q x) (Y x)) ∧
      ∀ (k : ℕ) (u : ℕ → ℝ), StrictMonoOn u (Icc 0 k) → (∀ i ≤ k, u i ∈ Icc a b) →
        variation Y u k ≤ D*(1+pieceCost P p) := by
  choose E _ he using fun j : Fin (n+1) => optimal_variation hH (Nat.le_of_lt_succ j.isLt)
  obtain ⟨D,hD⟩ := Finite.bddAbove_range E
  refine ⟨max 0 D,le_max_left _ _,?_⟩
  intro j hj P p Q a b hp
  let i : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  obtain ⟨W,hw,hv⟩ := he i P p Q a b hp
  exact ⟨W,hw,fun k u hu ha => (hv k u hu ha).trans (mul_le_mul_of_nonneg_right
    ((hD (mem_range_self i)).trans (le_max_right _ _)) (add_nonneg zero_le_one
      (pieceCost_nonneg _ _)))⟩

theorem frame_estimate (n : ℕ) [NeZero n] (hH : 1 ≤ H) (L : ℝ) :
    ∃ C > (0 : ℝ), ∀ (a b ε h R : ℝ) (ζ : ℂ) (A Q : Path n) (P : Mesh) (p : ℕ → ℕ),
      b-a ≤ L → 0 < ε → ContinuousOn A (Icc a b) → pieces P p Q a b →
      (∀ x ∈ Icc a b, ‖Q x - A x‖ ≤ h) → 1 ≤ R → ‖ζ‖ ≤ R →
      ∀ j ≤ n, (∀ u ∈ Icc a b, framed H j (A u)) → intervalPairs a b fun x t =>
        exp (-S A j x t/ε) * vol j (U (interp A Q ζ) ε x t) ≤
          C * exp (C * pieceCost P p + C*R*h/ε) := by
  obtain ⟨D,_,hv⟩ := all_variations (n := n) hH
  let B := frameCost n H
  let r := rateCost n H
  have hb : 0 < B := zero_lt_one.trans_le (frameCost_one n hH)
  have hr : 0 < r := rateCost_pos n H
  let d := n*B*D
  let K := B^(2*n)
  let C := max (K * exp (L*r + d)) (max d (L*r))
  have hk : 0 < K := by unfold K;positivity
  refine ⟨C,lt_of_lt_of_le (mul_pos hk (exp_pos _)) (le_max_left _ _),?_⟩
  intro a b ε h R ζ A Q P p hl he ha hp hc hR hz j hj hf t ht x hx
  obtain ⟨W,hw,hvar⟩ := hv j hj P p Q a b hp
  apply (mul_le_mul_of_nonneg_left
    (frame_propagation hH hj he ha hp hR hz hc hf hw hvar ht hx) (exp_pos _).le).trans
  rw [← mul_assoc (n * frameCost n H) D]
  exact scale_prefactor he hR ((norm_nonneg _).trans (hc _ ht))
    hk.le hr.le ((sub_le_sub hx.2 ht.1).trans hl) (pieceCost_nonneg P p)
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) _

end Algebraic
end Crossing
