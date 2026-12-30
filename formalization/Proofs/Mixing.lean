module

public import Proofs.DerivBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {W : ℕ → ℝ} {o : Gauge} {Z : Mat n}
open Real Matrix Replacement
variable {σ C₀ C₁ D R s r κ : ℝ}
variable {l j₁ j₂ : Fin n}
open BlockFlows

namespace Terminal

def difference (Z : Mat n) (i j : Fin n) := Z i i - Z j j

def mix (T : Terminal n) (x : ℝ) : Mat n :=
  Matrix.of fun i j => if i ≠ j ∧ T.G.group i = T.G.group j then
    T.D x i j / difference (T.Λ x) i j else 0

def mixVelocity (T : Terminal n) (x : ℝ) : Mat n :=
  Matrix.of fun i j => if i ≠ j ∧ T.G.group i = T.G.group j then
    (diffAt T.D T.c T.b x i j * difference (T.Λ x) i j -
      T.D x i j * difference (diffAt T.Λ T.c T.b x) i j) / difference (T.Λ x) i j ^ 2 else 0

def diagonalD (T : Terminal n) (x : ℝ) :=
  Matrix.diagonal fun i => T.D x i i

theorem mix_diag (T : Terminal n) (x : ℝ) : T.G.diag (T.mix x) = T.mix x :=
  Groups.diag_iff.mpr fun _ _ h => by simp [mix,h]

theorem mixV_diag (T : Terminal n) (x : ℝ) : T.G.diag (T.mixVelocity x) = T.mixVelocity x :=
  Groups.diag_iff.mpr fun _ _ h => by simp [mixVelocity,h]

theorem difference_bound (hz : ‖Z‖ ≤ M) (i j : Fin n) : ‖difference Z i j‖ ≤ 2*M := by
  rw [two_mul]
  exact (norm_sub_le ..).trans (add_le_add ((entry_le Z _ _).trans hz) ((entry_le Z _ _).trans hz))

namespace data
def mixCost (n : ℕ) (M F δ : ℝ) :=
  matrixCost n * (dBound F / δ + (dBound F * (2*baseCost |M| |F|) +
    dBound F * (2*baseCost |M| |F|)) / δ^2)

theorem mixCost_nn (n : ℕ) (M F : ℝ) (hδ : 0 < δ) : 0 ≤ mixCost n M F δ := by
  have := matrixCost_pos n
  unfold mixCost dBound baseCost
  positivity

variable (h : T.data M L g F H₀) (hs : simplePairs T.G T.A T.c T.b M₂ δ)
  (hp : eigenFrame T.G T.A T.P T.c T.b F)
include h hs hp

theorem mix_deriv (hx : x ∈ Icc T.c T.b) :
    HasDerivWithinAt T.mix (T.mixVelocity x) (Icc T.c T.b) x := by
  have hd := (h.Ddiff hp _ hx).hasDerivWithinAt
  have ha := (h.lambda_diff _ hx).hasDerivWithinAt
  apply deriv_of_entries
  intro i j
  by_cases hij : i ≠ j ∧ T.G.group i = T.G.group j
  · simp only [mix,mixVelocity,Matrix.of_apply,ite_eq_left hij]
    exact (entry_deriv hd i j).div ((entry_deriv ha i i).sub (entry_deriv ha j j))
      (norm_pos_iff.mp (hs.1.trans_le (h.lambda_sep hs hp hx hij.1)))
  simp only [mix,mixVelocity,Matrix.of_apply,ite_eq_right hij]
  exact hasDerivWithinAt_const _ _ _

theorem mix_bound (hx : x ∈ Icc T.c T.b) :
    ‖T.mix x‖ ≤ mixCost n M F δ ∧ ‖T.mixVelocity x‖ ≤ mixCost n M F δ := by
  have hd := hs.1
  have hm := baseCost_pos M F
  have hf : 0 ≤ dBound F := by unfold dBound;positivity
  have ha := h.reg.bound x hx
  have hb := (h.Dreg hp).bound x hx
  have hc := ((h.Dreg hp).deriv_bound h.sep.cb (h.Ddiff hp) hx).2
  have hr := (h.reg.deriv_bound h.sep.cb h.lambda_diff hx).2
  unfold mixCost
  constructor
  · apply norm_of_entries (by positivity)
    intro i j
    rw [mix,Matrix.of_apply]
    split
    · rename_i h'
      rw [norm_div]
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact div_le_div₀ hf ((entry_le _ _ _).trans hb) hd (h.lambda_sep hs hp hx h'.1)
    rw [norm_zero];positivity
  apply norm_of_entries (by positivity)
  intro i j
  rw [mixVelocity,Matrix.of_apply]
  split
  · rename_i h'
    apply le_add_of_nonneg_of_le (by positivity)
    rw [norm_div,norm_pow]
    apply div_le_div₀ (by positivity) _ (by positivity)
      (pow_le_pow_left₀ hd.le (show δ ≤ ‖difference (T.Λ x) i j‖ from h.lambda_sep hs hp hx h'.1) 2)
    apply (norm_sub_le ..).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul ((entry_le _ _ _).trans hc) (difference_bound ha _ _)
      (norm_nonneg _) hf) (mul_le_mul ((entry_le _ _ _).trans hb) (difference_bound hr _ _)
      (norm_nonneg _) hf)
  rw [norm_zero];positivity


omit h hs in
theorem lambda_diag (hx : x ∈ Icc T.c T.b) :
    T.Λ x = Matrix.diagonal (fun l => T.Λ x l l) := by
  ext i j
  by_cases e : i = j
  · subst j; rw [diagonal_apply_eq]
  rw [diagonal_apply_ne _ e]
  exact (hp.2.2 _ hx).2.1 i j e

theorem mix_commutator (hx : x ∈ Icc T.c T.b) :
    T.Λ x * T.mix x - T.mix x * T.Λ x = T.G.diag (T.D x) - T.diagonalD x := by
  rw [lambda_diag hp hx]
  ext i j
  rw [Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.sub_apply,diagonalD,
    Matrix.diagonal_apply,Groups.diag,Matrix.of_apply,mix,Matrix.of_apply]
  by_cases e : i = j
  · subst j; simp
  rw [ite_eq_right e]
  by_cases f : T.G.group i = T.G.group j
  · rw [ite_eq_left ⟨e,f⟩,ite_eq_left f,sub_zero,
      mul_comm (_ / _),← sub_mul]
    exact mul_div_cancel₀ _ (norm_pos_iff.mp (hs.1.trans_le (h.lambda_sep hs hp hx e)))
  simp [f]

end data
end Terminal
end Crossing

