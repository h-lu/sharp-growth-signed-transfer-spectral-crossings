module

public import Proofs.Projection
public import Proofs.Labels

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Spectral
variable {n : ℕ} {Y X Z P : Mat n} {z w : ℂ} {v : Vec n} {s : Set ℂ}

open Matrix
variable {u : Fin n → ℂ}

def colVec (P : Mat n) (i : Fin n) : Vec n := WithLp.toLp 2 (P.col i)
def pack (f : Fin n → Vec n) : Mat n := Matrix.of fun i j => f j i

theorem col_mul (X Y : Mat n) (i : Fin n) :
    colVec (X*Y) i = act X (colVec Y i) := rfl

theorem col_range (X : Mat n) (i : Fin n) : colVec X i ∈ LinearMap.range (op n X) := by
  refine ⟨WithLp.toLp 2 (Pi.single i 1),?_⟩
  rw [op_act]
  change WithLp.toLp 2 (X *ᵥ Pi.single i 1) = _
  rw [mulVec_single, MulOpposite.op_one,one_smul]
  rfl

theorem col_det (h : LinearMap.range (op n P) = ⊤) : P.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit]
  intro v
  obtain ⟨w,hw⟩ := LinearMap.range_eq_top.mp h (WithLp.toLp 2 v)
  rw [op_act] at hw
  exact ⟨w, congrArg (fun x : Vec n => x.ofLp) hw⟩

theorem fiber_dim (hu : labels Y u) (z : ℂ) :
    Module.finrank ℂ (space Y z) = Fintype.card {i // u i = z} := by
  rw [dimension, ← hu, Multiset.count_map, Fintype.card_subtype]
  simp only [eq_comm (a := z)]
  rfl

def basis (hu : labels Y u) (z : ℂ) : Module.Basis {i // u i = z} ℂ (space Y z) :=
  (Module.finBasisOfFinrankEq ℂ _ (fiber_dim hu z)).reindex (Fintype.equivFin _).symm

def initial (hu : labels Y u) : Mat n := pack fun i => (basis hu (u i) ⟨i,rfl⟩).val

theorem col_initial (hu : labels Y u) (i : Fin n) (h : u i = z) :
    colVec (initial hu) i = (basis hu z ⟨i,h⟩).val := by
  subst z
  rfl

theorem initial_det (hu : labels Y u) : (initial hu).det ≠ 0 := by
  apply col_det
  apply span Y
  intro z _ v hv
  have hs : ∀ i, (basis hu z i).val ∈ LinearMap.range (op n (initial hu)) := by
    rintro ⟨i,hi⟩
    rw [← col_initial hu i hi]
    exact col_range _ _
  let b := basis hu z
  let w : space Y z := ⟨v,hv⟩
  have e := congrArg (space Y z).subtype (b.sum_repr w)
  rw [map_sum] at e
  change _ = v at e
  rw [← e]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (hs i)

theorem initial_mem (hu : labels Y u) (i : Fin n) :
    colVec (initial hu) i ∈ space Y (u i) := (basis hu _ ⟨i,rfl⟩).property

theorem initial_ne (hu : labels Y u) (i : Fin n) : colVec (initial hu) i ≠ 0 := by
  intro h
  exact (basis hu (u i)).ne_zero ⟨i,rfl⟩ (Subtype.ext h)

end Spectral
end Crossing

