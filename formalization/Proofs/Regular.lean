module

public import Proofs.Power

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Propagation
open Real Adapt
variable {n m : ℕ} {s M L ρ K ε d a b x y δ r : ℝ} {A : Path n} {P : Mesh}

/-- The mesh and the full complex-parameter estimate, sharing one constant. -/
def Grids (n m : ℕ) (s M L ρ : ℝ) :=
  ∃ C ≥ (1:ℝ), nearZero fun ε => ∀ (a b : ℝ) (A : Path n),
    admissible m s M L ρ a b A → ∃ P : Mesh, P.onInterval a b ∧
      P.budget m L C (scale m s ε) ε ∧ estimate P A m a b ε (scale m s ε) C

theorem simple_grids (h : parameters n 1 s M L ρ) : Grids n 1 s M L ρ := by
  obtain ⟨-,hn,hs,-,hM,-,hr⟩ := h
  have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  obtain ⟨W⟩ := bounds_exist n 1 M hr le_rfl
  let H := M+1
  let K := Simple.cost n (invCost n*W.maxSize) ρ H L
  have hK : 1 ≤ K := Simple.cost_spec.1
  refine ⟨expense n K L,hK.trans (expense_ge _ _ _),?_⟩
  unfold nearZero
  filter_upwards [near_pos,eps_tends.eventually_lt_const zero_lt_one] with ε he he'
  intro a b A ha
  obtain ⟨hp,hf,hc⟩ := Mesh.grid_spec ha.1 he
  have hb : ((Mesh.grid a b ε).cells:ℝ) ≤ 1+L/ε := by
    rw [add_comm]
    exact hc.trans (add_le_add_left (div_le_div_of_nonneg_right ha.2.1 he.le) _)
  refine ⟨_,hp,by rwa [Mesh.budget,ite_eq_left rfl],?_⟩
  apply Simple.uniform W hp ha.2.1 ha.2.2.1.continuous ha.good _ hr (by unfold H; positivity)
    he he'.le (scale_pos _ _ he) hb
  intro i hi u hu
  rw [scale_of_simple]
  exact (ha.size hs hM hp hf i hi u hu).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (by positivity))

theorem holder_grids (h : parameters n m s M L ρ) (hm : 1 < m) (hs' : s ≤ 1) :
    Grids n m s M L ρ := by
  obtain ⟨-,hn,hs,-,hM,-,hr⟩ := h
  have : NeZero n := ⟨(zero_lt_one.trans (hm.trans_le hn)).ne'⟩
  obtain ⟨W⟩ := bounds_exist n m M hr hm.le
  obtain ⟨δ,hδ,hδ'⟩ := subscale_exists hs M W.radius_pos
  let D := L/δ+1
  let K := expense n (Fixed.cost W D) L
  have hK : 1 ≤ K := (Fixed.cost_spec W D).1.trans (expense_ge _ _ _)
  refine ⟨max D K,hK.trans (le_max_right _ _),?_⟩
  unfold nearZero
  filter_upwards [near_pos,eps_tends.eventually_lt_const zero_lt_one] with ε he he'
  intro a b A ha
  let d := scale m s ε
  have hd : 0 < d := scale_pos _ _ he
  have hde := eps_le_scale hm.le hs he he'.le
  have hδd : 0 < δ*ε/d := by positivity
  obtain ⟨hp,hf,-⟩ := Mesh.grid_spec ha.1 hδd
  have hc := Mesh.count_grid ha.1 ha.2.1 hδ he hde
  have hx : M*(δ*ε/d)^(min s 1) ≤ W.radius*d^m := by
    rw [min_eq_left hs',mul_div_assoc, mul_rpow hδ.le (div_pos he hd).le,← mul_assoc]
    exact mul_le_mul hδ' (scale_balance hm hs he he'.le) (by positivity) W.radius_pos.le
  have hs' : size (Mesh.grid a b (δ*ε/d)) A (W.radius*d^m) :=
    fun i hi u hu => (ha.size hs hM hp hf i hi u hu).trans hx
  refine ⟨_,hp,?_,(Fixed.uniform W hp ha.2.1 ha.2.2.1.continuous ha.good hs'
    he hd hc).mono he hd (zero_le_one.trans hK) (le_max_right _ _)⟩
  rw [Mesh.budget,ite_eq_right hm.ne']
  exact hc.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le) he.le)

end Propagation
end Crossing
