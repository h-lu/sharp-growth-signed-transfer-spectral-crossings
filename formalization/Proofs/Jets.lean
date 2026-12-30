module

public import Proofs.Implicit

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Cluster
open Adapt
variable {n m k : ℕ} {B : Mat n} {S : Finset (Fin n)} {u : Fin n → ℂ} {z : ℂ}

section Vertical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E × ℂ → ℂ}

def jet (f : E × ℂ → ℂ) (k : ℕ) (p : E × ℂ) := iteratedDeriv k (fun z => f (p.1,z)) p.2

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem jet_next (f : E × ℂ → ℂ) (k : ℕ) (x : E) (z : ℂ) :
    deriv (fun w => jet f k (x,w)) z = jet f (k+1) (x,z) := by
  simp only [jet,iteratedDeriv_succ]

theorem jet_smooth (hf : ContDiff ℂ ⊤ f) (k : ℕ) : ContDiff ℂ ⊤ (jet f k) := by
  induction k with
  | zero => rwa [show jet f 0 = f by funext p; simp [jet]]
  | succ k ih =>
    have heq : jet f (k+1) = fun q => fderiv ℂ (jet f k) q (0,1) := by
      funext p
      rw [← jet_next]
      exact (partial_z (ih.of_le le_top) p.1 p.2).deriv
    rw [heq]
    exact (ih.fderiv_right le_top).clm_apply contDiff_const
end Vertical

def detAt (p : Mat n × ℂ) : ℂ := (pencil p.1 p.2).det
def factors (p : (Fin n → ℂ) × ℂ) : ℂ := ∏ i, (p.2 - p.1 i)

theorem detAt_smooth (n : ℕ) : ContDiff ℂ ⊤ (detAt (n := n)) :=
  det_smooth.comp ((contDiff_snd.smul contDiff_const).sub contDiff_fst)

theorem factors_smooth (n : ℕ) : ContDiff ℂ ⊤ (factors (n := n)) := by
  unfold factors
  fun_prop

theorem detAt_eq (hu : labels B u) (z : ℂ) : detAt (B,z) = factors (u,z) := by
  rw [detAt,pencil, Matrix.smul_one_eq_diagonal, ← Matrix.scalar_apply, ← Matrix.eval_charpoly,
    (IsAlgClosed.splits _).eval_eq_prod_roots, B.charpoly_monic.leadingCoeff,one_mul,
    ← show Finset.univ.val.map u = B.charpoly.roots from hu,Multiset.map_map]
  rfl

theorem jet_eq (hu : labels B u) (z : ℂ) (k : ℕ) : jet detAt k (B,z) = jet factors k (u,z) := by
  unfold jet
  simp only [detAt_eq hu]

theorem factors_eq (hu : ∀ i ∈ S, u i = z) (w : ℂ) :
    factors (u,w) = (w-z)^S.card * ∏ i ∈ Sᶜ, (w-u i) := by
  unfold factors
  rw [← S.prod_mul_prod_compl]
  congr 1
  rw [← Finset.prod_const]
  exact Finset.prod_congr rfl fun i hi => by simp only [hu _ hi]

theorem jet_vanish (hu : ∀ i ∈ S, u i = z) (hk : k < S.card) :
    jet factors k (u,z) = 0 := by
  let V := fun w : ℂ => ∏ i ∈ Sᶜ, (w-u i)
  have hV : ∀ w, AnalyticAt ℂ V w := by unfold V; intro w; fun_prop
  obtain ⟨R,_,h⟩ := iteratedDeriv_mul_pow_sub_of_analytic (k := k) (t := S.card-k)
    (R := fun w => factors (u,w)) (z₀ := z) hV (by
      rw [Nat.add_sub_of_le hk.le]
      exact factors_eq hu)
  exact (h z).trans (by rw [sub_self,zero_pow (Nat.sub_pos_of_lt hk).ne',zero_mul])

theorem jet_nonzero (hu : ∀ i ∈ S, u i = z) (hv : ∀ i ∈ Sᶜ, u i ≠ z) :
    jet factors S.card (u,z) ≠ 0 := by
  let V := fun w : ℂ => ∏ i ∈ Sᶜ, (w-u i)
  have hV : ∀ w, AnalyticAt ℂ V w := by unfold V; intro w; fun_prop
  have hz : V z ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i hi => sub_ne_zero.mpr (hv i hi).symm)
  obtain ⟨R,_,h⟩ := iteratedDeriv_mul_pow_sub_of_analytic (k := S.card) (t := 0)
    (R := fun w => factors (u,w)) (z₀ := z) hV (factors_eq hu)
  change iteratedDeriv S.card (fun w => factors (u,w)) z ≠ 0
  rw [h]
  simp [hz,Nat.factorial_ne_zero]


theorem center_at (hB : labels B u) (hu : ∀ i ∈ S, u i = z) (hv : ∀ i ∈ Sᶜ, u i ≠ z)
    (hm : 1 ≤ S.card) :
    ∃ (c : Mat n → ℂ) (L : ℝ), ContDiff ℝ 2 c ∧ 0 < L ∧
      ∀ᶠ q in 𝓝 (B,z), ‖q.2 - c q.1‖ ≤ L * ‖jet detAt (S.card-1) q‖ := by
  apply center ((jet_smooth (detAt_smooth n) (S.card-1)).of_le le_top)
  · rw [jet_eq hB]
    exact jet_vanish hu (by omega)
  · rw [jet_next,Nat.sub_add_cancel hm,jet_eq hB]
    exact jet_nonzero hu hv

end Cluster
end Crossing
