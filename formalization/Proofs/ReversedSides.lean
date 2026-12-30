module

public import Proofs.ReverseIncoming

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

theorem reverse_losses (G : Groups n) (Z : Mat n) (ε : ℝ) (v : Vec n) :
    lossList G (Z*reverseMat n) ε (act (reverseMat n) v) = lossList G Z ε v := by
  let R := reverseMat n
  have hi : Isometry (act R) := by
    apply Isometry.of_dist_eq
    intro v w
    rw [dist_eq_norm_sub,dist_eq_norm_sub,act,act,← map_sub]
    exact reverse_norm _
  have he (I : Rows n) : kerRows (Z*R) I = act R '' kerRows Z I := by
    ext w
    constructor
    · intro hw
      refine ⟨act R w,kerRows.mem.mpr (fun i hi => ?_),?_⟩
      · rw [← act_mul];exact kerRows.mem.mp hw i hi
      rw [← act_mul,show R * R = 1 from reverse_cancel n,act_one]
    rintro ⟨u,hu,rfl⟩
    apply kerRows.mem.mpr
    intro i hi
    rw [← act_mul,mul_assoc,show R * R = 1 from reverse_cancel n,mul_one]
    exact kerRows.mem.mp hu i hi
  have hu : unit (act R v) = act R (unit v) := by
    rw [unit,unit,act_scale,reverse_norm]
  funext i
  unfold lossList
  change -logWeight ε (Metric.infDist (unit (act R v)) (kerRows (Z*R) _)) = _
  rw [hu,he,Metric.infDist_image hi]
  rfl

theorem Groups.valid.rev_support (hg : G.valid) (v : Vec n) :
    supported (G.flip.part 0) (act (reverseMat n) v) ↔ supported (G.part G.last) v := by
  constructor
  · intro h i hi
    have he := h i.rev (by rwa [hg.mem_flip,Fin.rev_rev])
    rwa [reverse_act,Fin.rev_rev] at he
  intro h i hi
  rw [reverse_act]
  exact h i.rev (mt (hg.mem_flip i).mpr hi)

theorem Groups.valid.rev_entry (hg : G.valid) (v : Vec n) :
    ‖restrictVec (act (reverseMat n) v) (G.flip.part 0)‖ = ‖restrictVec v (G.part G.last)‖ := by
  have he : cutVec (act (reverseMat n) v) (G.flip.part 0) =
      act (reverseMat n) (cutVec v (G.part G.last)) := by
    ext i
    simp only [cut_apply,reverse_act,hg.mem_flip]
  rw [← norm_cut,← norm_cut,he,reverse_norm]

namespace Passage

def outgoing (P : Passage n k) (l x : ℝ) : Side n :=
  ⟨P.G,fun i => P.γ i*x^2/2,P.rotation (l*x^2/2),1⟩

def inward (P : Passage n k) (l : ℝ) : Side n :=
  ⟨P.G.flip,fun i => -P.γ (P.G.last-i)/2,reverseMat n * P.rotation (-l/2) * reverseMat n,
    reverseMat n⟩

def reversed (P : Passage n k) := P.connector * reverseMat n

namespace bounded
variable (h : P.bounded M g)
include h

theorem out_V (l x : ℝ) : (P.outgoing l x).V (1/l) = P.free (l*x^2/2) := by
  rw [h.factor,Side.V,scalarFlow,Groups.dilate,outgoing]
  simp only
  congr 3
  funext i
  congr 2
  rw [one_div,div_inv_eq_mul]
  ring

theorem in_V (l : ℝ) :
    (P.inward l).V (1/l) * reverseMat n = reverseMat n * P.free (-l/2) := by
  have he : (P.inward l).scaleMat (1/l) * reverseMat n =
      reverseMat n * P.scalarFlow (-l/2) := by
    rw [reverse_left,reverse_right]
    ext i j
    simp only [submatrix_apply,id_eq,Side.scaleMat,Groups.dilate,diagonal_apply,
      Side.rate,inward,scalarFlow,h.groups.flip_eq]
    have hij : i = j.rev ↔ i.rev = j := by
      constructor <;> rintro rfl <;> simp
    split
    · next h' =>
      rw [ite_eq_left (hij.mp h'),one_div,div_inv_eq_mul]
      congr 2
      ring
    next h' => rw [ite_eq_right (mt hij.mpr h')]
  change (P.inward l).scaleMat _ * (reverseMat n * _ * reverseMat n) * reverseMat n = _
  rw [mul_assoc,mul_assoc,reverse_cancel,mul_one,← mul_assoc,he,h.factor,mul_assoc]

theorem weighted_eq (l x : ℝ) :
    weighted (P.outgoing l x) (P.inward l) P.reversed (1/l) = P.model l x := by
  rw [weighted,h.out_V,show (P.outgoing l x).T = 1 from rfl,one_mul,
    show (P.inward l).T = reverseMat n from rfl,mul_assoc _ ((P.inward l).V _),h.in_V,
    reversed,model]
  simp only [mul_assoc,← mul_assoc (reverseMat n) (reverseMat n),reverse_cancel,one_mul]

theorem incident_eq (l : ℝ) (v : Vec n) :
    (P.inward l).incident (1/l) v = act (reverseMat n) (P.incoming l v) := by
  rw [Side.incident,show (P.inward l).T = reverseMat n from rfl,h.in_V,act_mul]
  rfl

theorem losses_eq (l : ℝ) (v : Vec n) :
    lossList P.G P.reversed (1/l) ((P.inward l).incident (1/l) v) = P.losses l v := by
  rw [h.incident_eq,reversed,reverse_losses]
  rfl

theorem leading_eq (l x : ℝ) (j : ℕ) :
    (P.outgoing l x).leading j + (P.inward l).leading j = P.weightSum j x := by
  rw [Side.leading,Side.leading,weightSum,← Finset.sum_add_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [outgoing,inward,h.groups.flip_eq]
    split <;> ring

end bounded
end Passage
end Crossing
