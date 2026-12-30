module

public import Proofs.FullPair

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

namespace Coupling
variable {J D B S : RMat n} {γ : ℕ → ℝ}

/-- Columns are vectorized words, equal to the standard basis at one parameter. -/
theorem full_locus [NeZero n] (hd : nonScalar D) :
    ∃ U : Set (RMat n), IsOpen U ∧ Dense U ∧ ∀ S ∈ U, pair D S = ⊤ := by
  obtain ⟨B,hB⟩ := some_pair hd
  let ι := Fin n × Fin n
  have h (q : ι) := lift_pair (B := B) (D := D)
    (X := Matrix.single q.1 q.2 (1:ℂ)) (by rw [hB];trivial)
  choose F hf he hm using h
  let W : RMat n → Matrix ι ι ℂ := fun S => Matrix.of fun p q => F q S p.1 p.2
  have hW : entries W := fun p q => hf q p.1 p.2
  have hi : W B = 1 := by
    ext ⟨i,j⟩ ⟨p,q⟩
    simp [W,he,Matrix.single_apply,Matrix.one_apply,eq_comm]
  obtain ⟨ho,hde⟩ := locus (S := B) hW.det (by rw [hi,det_one];exact one_ne_zero)
  refine ⟨_,ho,hde,?_⟩
  intro S hS
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det (W S)).mpr (isUnit_iff_ne_zero.mpr hS))
  refine eq_top_iff.mpr ?_
  intro Z _
  obtain ⟨c,hc⟩ := hs (fun p => Z p.1 p.2)
  have hz : Z = ∑ q, c q • F q S := by
    ext i j
    have h' := congrFun hc (i,j)
    simpa only [W,mulVec,dotProduct,of_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,mul_comm] using h'.symm
  rw [hz]
  exact (pair D S).sum_mem fun q _ => (pair D S).smul_mem (hm q S) _

theorem nonscalar (h : driftClass G D γ M g) : nonScalar D := by
  obtain ⟨hg,hg₂,hpos,_,_,_,hcut,hroot⟩ := h
  intro d he
  have hγ (i : ℕ) (hi : i < G.count) : d = γ i := by
    apply (hroot i hi).2 (d:ℂ)
    have h' : block G (cx D) i = (d:ℂ) • (1 : Matrix (G.part i) (G.part i) ℂ) := by
      rw [he]
      ext p q
      by_cases hp : p = q
      · subst q;simp [block,rect,cx]
      simp [block,rect,cx,hp]
    rw [h',smul_one_eq_diagonal,charpoly_diagonal,Finset.prod_const,
      Polynomial.roots_pow,Polynomial.roots_X_sub_C,Multiset.nsmul_singleton,
      Multiset.mem_replicate]
    exact ⟨(Fintype.card_pos_iff.mpr (hg.nonempty hi)).ne',rfl⟩
  have hc := hcut 0 (by unfold Groups.last;omega)
  linarith [hγ 0 hg.1,hγ 1 (by omega)]

end Coupling
end Crossing
