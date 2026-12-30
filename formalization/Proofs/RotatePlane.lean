module

public import Proofs.AlternatingInput
public import Proofs.SpinFlow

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

namespace Passage
variable {ω : ℝ}

def turn (P : Passage n k) (v : Vec n) (s : ℝ) :=
  v + sin s • act P.J₀ v + (1-cos s) • act P.J₀ (act P.J₀ v)

@[simp] theorem turn_zero (P : Passage n k) (v : Vec n) : P.turn v 0 = v := by simp [turn]

theorem turn_deriv (h : P.offset+1 < n) (v : Vec n) (s : ℝ) :
    HasDerivAt (P.turn v) (act P.J₀ (P.turn v s)) s := by
  have h₁ := ((hasDerivAt_sin s).smul_const (act P.J₀ v)).const_add v
  have h₂ := ((hasDerivAt_cos s).const_sub 1).smul_const (act P.J₀ (act P.J₀ v))
  convert h₁.add h₂ using 1 <;> try rfl
  have hadd (x y : Vec n) : act P.J₀ (x+y) = act P.J₀ x + act P.J₀ y :=
    map_add (toEuclideanLin P.J₀) x y
  rw [turn,hadd,hadd,act_scale,act_scale,J_thrice h]
  module

theorem turn_exp (h : P.offset+1 < n) (v : Vec n) (s : ℝ) :
    act (NormedSpace.exp (s • P.J₀)) v = P.turn v s := by
  let : NeZero n := ⟨by omega⟩
  have hh := act_classical (A := fun _ => P.J₀) (ε := 1) (v := P.turn v) continuous_const
    (fun t => by rw [inv_one,one_smul]; exact turn_deriv h v t) s 0
  rwa [turn_zero,← matrix_exp_flow] at hh

theorem turn_add (h : P.offset+1 < n) (v : Vec n) (s t : ℝ) :
    P.turn (P.turn v t) s = P.turn v (s+t) := by
  simp only [← turn_exp h,← act_mul,← matrix_exp_add]

theorem turn_resonant (P : Passage n k) (hw : 0 < ω) (v : Vec n) (j : ℕ) :
    P.turn v (-resonant ω j*ω/2) = v := by
  have he : -resonant ω j*ω/2 = -((j:ℝ)*(2*π)) := by
    unfold resonant
    field_simp
    ring
  have hsin : sin ((j:ℝ)*(2*π)) = 0 := by
    rw [show (j:ℝ)*(2*π) = ((j*2:ℕ):ℝ)*π by push_cast;ring,sin_nat_mul_pi]
  rw [he]
  simp [turn,cos_nat_mul_two_pi,hsin]

namespace bounded
variable (hp : P.bounded M g)
include hp

theorem J_support (hr : P.rotating ω) (v : Vec n) : supported P.E (act P.J₀ v) := by
  intro i hi
  have h : i.val < P.offset := lt_of_not_ge (mt (hp.mem_E i).mpr hi)
  rw [J_apply (hp.first_pair hr.1)]
  split_ifs <;> simp only [Fin.ext_iff,secondE,firstE] at * <;> omega

theorem turn_support (hr : P.rotating ω) (hv : supported P.E v) (s : ℝ) :
    supported P.E (P.turn v s) :=
  (hv.add ((hp.J_support hr v).smul _)).add ((hp.J_support hr _).smul _)

theorem Ω_on_E (hr : P.rotating ω) (hv : supported P.E v) : act P.Ω v = ω • act P.J₀ v := by
  have hh := congrArg (fun X => act X (restrictVec v P.E)) hr.2.2.2
  rw [act_rect P.Ω _ hv,smul_act,act_rect P.J₀ _ hv] at hh
  ext i
  by_cases hi : i ∈ P.E
  · exact congrArg (fun z : Vect P.E => z ⟨i,hi⟩) hh
  rw [supported.act hp.diagΩ hv _ hi,((hp.J_support hr _).smul _) _ hi]

theorem rotate_E (hr : P.rotating ω) (hv : supported P.E v) (s : ℝ) :
    act (P.rotation s) v = P.turn v (s*ω) := by
  let : NeZero n := ⟨Nat.ne_of_gt hp.groups.dim_pos⟩
  have hh := act_classical (A := fun _ => P.Ω) (ε := 1) (v := fun t => P.turn v (t*ω))
    continuous_const (fun t => by
      rw [inv_one,one_smul,hp.Ω_on_E hr (hp.turn_support hr hv _)]
      have hu : HasDerivAt (fun t => t*ω) ω t := by simpa using (hasDerivAt_id' t).mul_const ω
      exact (turn_deriv (hp.first_pair hr.1) v _).scomp t hu) s 0
  rwa [zero_mul,turn_zero,← matrix_exp_flow] at hh

end bounded
end Passage
end Crossing
