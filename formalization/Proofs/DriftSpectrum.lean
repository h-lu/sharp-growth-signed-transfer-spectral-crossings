module

public import Proofs.DriftLabels
public import Proofs.DualRoots

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {G : Groups n} {P : Passage n k} {A Y : Path n}
  {X Z : Mat n} {v : Vec n} {ξ : Fin k → ℝ}
  {a b t x y x₀ l ε τ σ M g c B C D R r δ K μ p u s : ℝ}
open Real Matrix

theorem Groups.block_scalar (G : Groups n) (f : ℕ → ℝ) (i : ℕ) :
    block G (G.dilate f) i = (f i : ℂ) • (1 : Matrix (G.part i) (G.part i) ℂ) := by
  have he := G.block_dilate f 1 i
  rw [mul_one,block,block,rect_unit,← Complex.coe_smul] at he
  exact he

namespace Passage.bounded
variable (h : P.bounded M g)
include h

theorem diagΩ : P.G.diag P.Ω = P.Ω := by
  change P.G.diag (cx P.D - P.G.dilate P.γ) = _
  rw [Groups.diag_sub,h.diagD,Groups.dilate_diag]
  rfl

theorem boundΩ : ‖P.Ω‖ ≤ 2*M := by
  have hD : ‖P.G.dilate P.γ‖ ≤ M := by
    rw [Groups.dilate,l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg h.posM).mpr
    intro t
    have hi := h.groups.group_lt t
    rw [Complex.norm_real,Real.norm_of_nonneg (h.pos hi).le]
    exact (h.gamma_bounds hi).2
  exact (norm_sub_le (cx P.D) (P.G.dilate P.γ)).trans
    ((add_le_add h.boundD hD).trans_eq (two_mul M).symm)

theorem neutral {z : ℂ} (hz : z ∈ roots P.Ω) : z.re = 0 := by
  rw [Groups.roots_blocks h.groups h.diagΩ,Multiset.mem_bind] at hz
  obtain ⟨i,hi,hz⟩ := hz
  let I := P.G.part i
  have he : takeMat I P.Ω = takeMat I (cx P.D) - (P.γ i : ℂ) • (1 : Mat I.card) := by
    change takeMat I (cx P.D - P.G.dilate P.γ) = _
    rw [map_sub]
    have hd := P.G.block_scalar P.γ i
    congr 1
    rw [takeMat_apply]
    change (block P.G (P.G.dilate P.γ) i).submatrix _ _ = _
    rw [hd]
    change (P.γ i : ℂ) • (1 : Matrix I I ℂ).submatrix I.equivFin.symm I.equivFin.symm = _
    rw [submatrix_one _ I.equivFin.symm.injective]
  change z ∈ (rect P.Ω I I).charpoly.roots at hz
  rw [← charpoly_takeMat,he] at hz
  obtain ⟨w,hw⟩ := labels_exists (takeMat I (cx P.D))
  change z ∈ roots _ at hz
  rw [← hw.offset,Multiset.mem_map] at hz
  obtain ⟨p,_,rfl⟩ := hz
  have hr := hw.mem p
  rw [roots,charpoly_takeMat] at hr
  rw [Complex.sub_re,h.root (Finset.mem_range.mp hi) hr,Complex.ofReal_re,sub_self]

theorem drift_parts : parts (cx P.D) = parts (P.G.dilate P.γ) := by
  rw [parts,parts,Groups.roots_blocks h.groups h.diagD,
    Groups.roots_blocks h.groups (P.G.dilate_diag _),Multiset.map_bind,Multiset.map_bind]
  congr 1
  apply Multiset.bind_congr
  intro i hi
  have he : (block P.G (cx P.D) i).charpoly.roots.map Complex.re =
      (block P.G (cx P.D) i).charpoly.roots.map (fun _ => P.γ i) :=
    Multiset.map_congr rfl fun _ hz => h.root (Finset.mem_range.mp hi) hz
  rw [he,Multiset.map_const',Groups.block_scalar,Matrix.smul_one_eq_diagonal,charpoly_diagonal,
    Finset.prod_const,Polynomial.roots_pow,Polynomial.roots_X_sub_C,Multiset.nsmul_singleton,
    Multiset.map_replicate,Complex.ofReal_re,block,← charpoly_takeMat]
  simp [show (takeMat (P.G.part i) (cx P.D)).charpoly.roots.card = (P.G.part i).card from
    roots_card _]

theorem ordered : ∃ w, labels (cx P.D) w ∧ ∀ t : Fin n, (w t).re = P.γ (P.G.group t) := by
  obtain ⟨w,hw,ho⟩ := ordered_labels (cx P.D)
  have ha : Antitone (fun t : Fin n => ((P.γ (P.G.group t) : ℂ)).re) := by
    simp only [Complex.ofReal_re]
    exact fun _ _ ht => h.anti (h.groups.group_lt _) (h.groups.mono ht)
  refine ⟨w,hw,fun t => ?_⟩
  rw [← hw.alpha_eq ho,alpha,h.drift_parts]
  exact (labels_diagonal _).alpha_eq ha t

end Passage.bounded
end Crossing
