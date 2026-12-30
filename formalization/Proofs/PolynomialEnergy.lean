module

public import Proofs.PolynomialMatrix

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
open OAI.Release061 OAI.Release061.SignElimination
variable {Ω ι κ : Type} {c : Ω → ι → ℝ}

theorem additive_entry (X : Mat n) (i k : Index n j) :
    additive j X i k = ∑ r, ∑ s, X r s * additiveMap n j (single r s 1) i k := by
  have he : X = ∑ r, ∑ s, X r s • single r s (1:ℂ) := by
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single X
  rw [additive_eq]
  conv_lhs => rw [he]
  simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem array.compound {U : Ω → Mat n} (h : array c U) (i k : Index n j) :
    value c (fun x => additive j (U x) i k) := by
  simp_rw [additive_entry]
  apply value.sum
  intro r
  apply value.sum
  intro s
  exact (h r s).mul (value.const _)

def readVec (v : (κ × Bool) → ℝ) : Vect κ :=
  WithLp.toLp 2 fun i => ⟨v (i,false),v (i,true)⟩

theorem readVec_onto (v : Vect κ) : ∃ r, readVec r = v := by
  refine ⟨fun (i,b) => if b then (v i).im else (v i).re,?_⟩
  ext
  rfl

theorem readVec_poly (c : Ω → ι → ℝ) (i : κ) :
    value (more c (κ × Bool)) (fun z => readVec z.2 i) :=
  ⟨scalar.arg _ (i,false),scalar.arg _ (i,true)⟩

theorem array.act_entry {U : Ω → Mat n} (h : array c U)
    {v : Ω → Exterior n j} (hv : ∀ i, value c (fun x => v x i)) (i : Index n j) :
    value c (fun x => act (additive j (U x)) (v x) i) := by
  change value c (fun x => ∑ k, additive j (U x) i k * v x k)
  exact value.sum _ (fun k => (h.compound i k).mul (hv k))

theorem array.inner_scalar {U : Ω → Mat n} (h : array c U)
    {v : Ω → Exterior n j} (hv : ∀ i, value c (fun x => v x i)) :
    scalar c (fun x => inner ℝ (v x) (act (additive j (U x)) (v x))) := by
  simp only [PiLp.inner_apply,real_inner_eq_re_inner ℂ,RCLike.inner_apply,
    RCLike.re_to_complex,Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add]
  apply scalar.sum
  intro i
  have hi := h.act_entry hv i
  exact (hi.1.mul (hv i).1).add (hi.2.mul (hv i).2)

theorem array.dissipates {U : Ω → Mat n} (h : array c U) (j : ℕ)
    {r : Ω → ℝ} (hr : scalar c r) : test c (fun x => Dissipates j (U x) (r x)) := by
  let p := fun (x : Ω) (v : Exterior n j) =>
    inner ℝ v (act (additive j (U x)) v) ≤ r x * ‖v‖^2
  suffices ht : test c (fun x => ∀ z, p x (readVec z)) by
    apply ht.congr
    intro x
    constructor
    · intro hh v
      obtain ⟨z,rfl⟩ := readVec_onto v
      exact hh z
    exact fun hh z => hh _
  apply test.every
  have hv := readVec_poly (κ := Index n j) c
  apply ((h.lift _).inner_scalar (v := fun x => readVec x.2) hv).le
  apply (hr.lift _).mul
  simp only [EuclideanSpace.norm_sq_eq]
  exact scalar.sum _ fun i => (hv i).norm_sq

end Algebraic
end Crossing
