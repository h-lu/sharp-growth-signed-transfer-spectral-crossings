module

public import Proofs.PolynomialEnergy
public import Proofs.PivotUniform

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

def frame (H : ℝ) (S T : Mat n) := box H S ∧ box H T ∧ S*T=1

def optimal (H : ℝ) (j : ℕ) (Z S : Mat n) : Prop :=
  ∃ T, frame H S T ∧ ∀ (U V : Mat n) (r : ℝ),
    frame H U V → Dissipates j (U*Z*V) r → Dissipates j (S*Z*T) r

theorem closed_box (H : ℝ) : IsClosed {S : Mat n | box H S} := by
  unfold box
  rw [ofPred_forall]
  apply isClosed_iInter
  rintro ⟨i,j,b⟩
  have hf := continuous_id (X := Mat n) |>.matrix_elem i j
  cases b
  · exact isClosed_le (Complex.continuous_re.comp hf).abs continuous_const
  exact isClosed_le (Complex.continuous_im.comp hf).abs continuous_const

theorem closed_rate (H : ℝ) (j : ℕ) (Z : Mat n) (r : ℝ) :
    IsClosed {w : Mat n × Mat n | frame H w.1 w.2 ∧ Dissipates j (w.1*Z*w.2) r} := by
  rw [ofPred_and]
  apply IsClosed.inter
  · exact ((closed_box H).preimage continuous_fst).inter
      (((closed_box H).preimage continuous_snd).inter
        (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const))
  unfold Dissipates
  rw [ofPred_forall]
  apply isClosed_iInter
  intro v
  simp only [additive_eq]
  exact isClosed_le (continuous_const.inner (𝕜 := ℝ)
    ((continuous_act_mat v).comp ((additiveMap n j).continuous.comp
      ((continuous_fst.mul continuous_const).mul continuous_snd)))) continuous_const

theorem optimal_exists [NeZero n] (hH : 1 ≤ H) (hj : j ≤ n) (Z : Mat n) : ∃ S, optimal H j Z S := by
  let rates := {r : ℝ // ∃ U V : Mat n, frame H U V ∧ Dissipates j (U*Z*V) r}
  let E (r : rates) := {w : Mat n × Mat n | frame H w.1 w.2 ∧ Dissipates j (w.1*Z*w.2) r.1}
  have h1 : box H (1 : Mat n) := box_of_norm ((norm_one (α := Mat n)).le.trans hH)
  let r₀ : rates := ⟨_,1,1,⟨h1,h1,one_mul _⟩,dissipates_norm _ hj⟩
  have : Nonempty rates := ⟨r₀⟩
  have hdir : Directed (· ⊇ ·) E := by
    have hsub (r s : rates) (h : r.1 ≤ s.1) : E r ⊆ E s :=
      fun w hw => ⟨hw.1,hw.2.mono h⟩
    intro r s
    rcases le_total r.1 s.1 with h|h
    · exact ⟨r,Subset.rfl,hsub r s h⟩
    exact ⟨s,hsub s r h,Subset.rfl⟩
  have hc (r : rates) : IsCompact (E r) := by
    apply (isCompact_closedBall 0 (matrixCost n*(H+H))).of_isClosed_subset (closed_rate _ _ _ _)
    intro w hw
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    have hp := zero_le_one.trans hH
    exact max_le (hw.1.1.bound hp) (hw.1.2.1.bound hp)
  have he (r : rates) : (E r).Nonempty := by
    obtain ⟨U,V,hUV,hr⟩ := r.2
    exact ⟨(U,V),hUV,hr⟩
  obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed E hdir he hc
    (fun _ => closed_rate _ _ _ _)
  rw [mem_iInter] at hw
  exact ⟨w.1,w.2,(hw r₀).1,fun U V r hp hd => (hw ⟨r,U,V,hp,hd⟩).2⟩

end Algebraic
end Crossing
