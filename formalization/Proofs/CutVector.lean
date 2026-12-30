module

public import Proofs.SideBounds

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

def cutVec (v : Vec n) (I : Rows n) : Vec n :=
  WithLp.toLp 2 fun i => if i ∈ I then v i else 0

def insertVec (I : Rows n) (v : Vect I) : Vec n :=
  WithLp.toLp 2 fun i => if hi : i ∈ I then v ⟨i,hi⟩ else 0

@[simp] theorem cut_apply (v : Vec n) (I : Rows n) (i : Fin n) :
    cutVec v I i = if i ∈ I then v i else 0 := rfl

theorem cut_supported (v : Vec n) (I : Rows n) : supported I (cutVec v I) := by
  intro i hi
  simp [hi]

theorem cut_of_supported (h : supported I v) : cutVec v I = v := by
  ext i
  simp only [cut_apply]
  split
  · rfl
  exact (h _ ‹_›).symm

theorem insert_supported (v : Vect I) : supported I (insertVec I v) := by
  intro i hi
  simp [insertVec,hi]

@[simp] theorem restrict_insert (v : Vect I) : restrictVec (insertVec I v) I = v := by
  ext i
  simp [restrictVec,insertVec]

theorem norm_restrict (v : Vec n) (I : Rows n) :
    ‖restrictVec v I‖ = sqrt (∑ i ∈ I, ‖v i‖^2) := by
  rw [EuclideanSpace.norm_eq,← Finset.sum_coe_sort I (fun i => ‖v i‖^2)]
  rfl

theorem restrict_mono (h : I ⊆ J) (v : Vec n) :
    ‖restrictVec v I‖ ≤ ‖restrictVec v J‖ := by
  rw [norm_restrict,norm_restrict]
  exact sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _))

theorem restrict_le (v : Vec n) (I : Rows n) : ‖restrictVec v I‖ ≤ ‖v‖ := by
  refine (restrict_mono (Finset.subset_univ _) v).trans_eq ?_
  rw [norm_restrict,EuclideanSpace.norm_eq]

theorem supported.norm_restrict (h : supported I v) : ‖restrictVec v I‖ = ‖v‖ := by
  rw [Crossing.norm_restrict,EuclideanSpace.norm_eq]
  congr 1
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [h i hi])

theorem norm_insert (v : Vect I) : ‖insertVec I v‖ = ‖v‖ := by
  rw [← (insert_supported v).norm_restrict,restrict_insert]

theorem norm_cut (v : Vec n) (I : Rows n) : ‖cutVec v I‖ = ‖restrictVec v I‖ := by
  rw [← (cut_supported v I).norm_restrict]
  congr 1
  ext i
  simp [restrictVec]

theorem act_restrict (X : Mat n) (v : Vec n) (I : Rows n) :
    act (rows X I) v = restrictVec (act X v) I := rfl

theorem act_rect (X : Mat n) (I : Rows n) (h : supported J v) :
    act (rect X I J) (restrictVec v J) = act (rows X I) v := by
  ext i
  change ∑ j : J, X i.val j.val * v j.val = ∑ j, X i.val j * v j
  rw [Finset.sum_coe_sort J (fun j => X i.val j * v j)]
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by simp [h j hj]

theorem supported.smul (h : supported I v) (c : ℝ) : supported I (c • v) := by
  intro i hi
  simp [h _ hi]

theorem supported.add (h : supported I v) (h' : supported I u) : supported I (v+u) := by
  intro i hi
  simp [h _ hi,h' _ hi]

theorem supported.act (hd : G.diag Z = Z) (h : supported (G.part i) v) :
    supported (G.part i) (act Z v) := by
  intro k hk
  change ∑ j, Z k j * v j = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ∈ G.part i
  · rw [Groups.diag_iff.mp hd k j (by rw [Groups.mem_part.mp hj];exact mt Groups.mem_part.mpr hk),
      zero_mul]
  rw [h _ hj,mul_zero]

theorem act_scale {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℂ) (r : ℝ)
    (v : Vect κ) : act X (r • v) = r • act X v :=
  (Matrix.toEuclideanLin X).map_smul_of_tower r v

theorem norm_act_unit {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℂ)
    (v : Vect κ) : ‖act X (unit v)‖ = ‖act X v‖ / ‖v‖ := by
  rw [unit,act_scale,norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]

end Crossing

