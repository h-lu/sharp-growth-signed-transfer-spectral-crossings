module

public import Proofs.SignCuts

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
open OAI.Release061

theorem test_count {S : Set (Mat n × ℝ)} (h : PolynomialSignSet curveTest S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Mesh) (p : ℕ → ℕ) (Q : Path n) (a b : ℝ),
    pieces P p Q a b → ∀ r : ℝ, ∃ E : Finset ℝ, (E.card:ℝ) ≤ C*(1+pieceCost P p) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc x b, ¬hits E x y → ((Q x,r) ∈ S ↔ (Q y,r) ∈ S) := by
  classical
  induction h with
  | zero p₀ =>
    obtain ⟨d,hd⟩ := test_degree p₀
    refine ⟨1+d,by positivity,?_⟩
    intro P p Q a b h r
    obtain ⟨E,hE,he⟩ := test_root (p := p) (f := fun t => MvPolynomial.eval
      (curveTest (Q t,r)) p₀) h.1 d (fun i hi => hd _ _ _ _ (test_coord (h.2 i hi) r))
    exact ⟨E,hE,fun x hx y hy hxy => (he x hx y hy hxy).1⟩
  | positive p₀ =>
    obtain ⟨d,hd⟩ := test_degree p₀
    refine ⟨1+d,by positivity,?_⟩
    intro P p Q a b h r
    obtain ⟨E,hE,he⟩ := test_root (p := p) (f := fun t => MvPolynomial.eval
      (curveTest (Q t,r)) p₀) h.1 d (fun i hi => hd _ _ _ _ (test_coord (h.2 i hi) r))
    exact ⟨E,hE,fun x hx y hy hxy => (he x hx y hy hxy).2⟩
  | compl _ ih =>
    obtain ⟨C,hC,hc⟩ := ih
    refine ⟨C,hC,?_⟩
    intro P p Q a b h r
    obtain ⟨E,hE,he⟩ := hc P p Q a b h r
    exact ⟨E,hE,fun x hx y hy hxy => not_congr (he x hx y hy hxy)⟩
  | union _ _ ih ik =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨D,hD,hd⟩ := ik
    refine ⟨C+D,by positivity,?_⟩
    intro P p Q a b h r
    obtain ⟨E,hE,he⟩ := hc P p Q a b h r
    obtain ⟨F,hF,hf⟩ := hd P p Q a b h r
    refine ⟨E ∪ F,?_,?_⟩
    · apply le_trans (Nat.cast_le.mpr (Finset.card_union_le _ _))
      rw [Nat.cast_add,add_mul]
      exact add_le_add hE hF
    intro x hx y hy hn
    exact or_congr (he x hx y hy fun ⟨t,ht,h⟩ => hn ⟨t,Finset.mem_union_left _ ht,h⟩)
      (hf x hx y hy fun ⟨t,ht,h⟩ => hn ⟨t,Finset.mem_union_right _ ht,h⟩)

/-- A sample at a zero can charge either adjacent interval. -/
theorem point_count {u : ℕ → ℝ} (hu : StrictMonoOn u (Icc 0 k)) (r : ℝ) :
    (∑ i ∈ Finset.range k, if r ∈ Icc (u i) (u (i+1)) then (1:ℝ) else 0) ≤ 2 := by
  let E := (Finset.range k).filter fun i => r ∈ Icc (u i) (u (i+1))
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  suffices E.card ≤ 2 by exact_mod_cast this
  by_cases h : E.Nonempty
  · let i := E.min' h
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp (show i ∈ E from E.min'_mem h)
    have hsub : E ⊆ {i,i+1} := by
      intro j hj
      have hh : i ≤ j := E.min'_le _ hj
      obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
      have hi₀ := Finset.mem_range.mp hi
      have hj₀ := Finset.mem_range.mp hj
      have he : j ≤ i+1 := le_of_not_gt fun hlt =>
        (hu ⟨Nat.zero_le _,hi₀⟩ ⟨Nat.zero_le _,hj₀.le⟩ hlt).not_ge (hj'.1.trans hi'.2)
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans (by simp)
  simp [Finset.not_nonempty_iff_eq_empty.mp h]

end Algebraic
end Crossing
