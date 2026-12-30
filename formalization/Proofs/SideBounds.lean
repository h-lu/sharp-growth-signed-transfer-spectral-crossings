module

public import Proofs.MaximumLaw
public import Crossing.Connection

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

theorem Groups.det_blocks (hg : G.valid) (hd : G.diag Z = Z) :
    Z.det = ∏ i ∈ Finset.range G.count, (block G Z i).det := by
  have ht : Z.BlockTriangular G.group := fun _ _ h => diag_iff.mp hd _ _ (ne_of_gt h)
  rw [ht.det,hg.image]
  exact Finset.prod_congr rfl fun i _ => det_submatrix_equiv_self (G.partEquiv i).symm (block G Z i)

theorem invBound.mul (hx : invBound X B) (hy : invBound Y C) : invBound (X*Y) (B*C) := by
  refine ⟨det_prod hx.1 hy.1,(norm_mul_le ..).trans (mul_le_mul hx.2.1 hy.2.1 (norm_nonneg _)
    ((norm_nonneg _).trans hx.2.1)),?_⟩
  rw [Matrix.mul_inv_rev,mul_comm]
  exact (norm_mul_le ..).trans (mul_le_mul hy.2.2 hx.2.2 (norm_nonneg _) ((norm_nonneg _).trans hy.2.2))

theorem invBound.star (hz : invBound Z B) : invBound Zᴴ B := by
  simpa [invBound,det_conjTranspose,← Matrix.conjTranspose_nonsing_inv,
    Matrix.l2_opNorm_conjTranspose] using hz

theorem invBound.mono (hx : invBound X B) (h : B ≤ C) : invBound X C :=
  ⟨hx.1,hx.2.1.trans h,hx.2.2.trans h⟩

theorem invBound.lower (hx : invBound X B) (u : Vec n) : ‖u‖ ≤ B * ‖act X u‖ := by
  exact calc
    _ = ‖act X⁻¹ (act X u)‖ := by rw [← act_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx.1),act_one]
    _ ≤ _ := (norm_act_le ..).trans (mul_le_mul_of_nonneg_right hx.2.2 (norm_nonneg _))

theorem invBound.upper (hx : invBound X B) (u : Vec n) : ‖act X u‖ ≤ B * ‖u‖ :=
  (norm_act_le ..).trans (mul_le_mul_of_nonneg_right hx.2.1 (norm_nonneg _))

theorem invBound.left (hx : invBound X (exp C)) (Y : Mat n) : boundedLeft (X*Y) Y C :=
  ⟨X,rfl,hx⟩

theorem invBound.log_volume_right (hx : invBound X (exp C)) (hd : Y.det ≠ 0) (hj : j ≤ n) :
    |log (vol j (Y*X)) - log (vol j Y)| ≤ j*C := by
  have h := (hx.star.left Yᴴ).log_volume (by simp [det_conjTranspose,hd]) hj
  rwa [← conjTranspose_mul,vol,vol,wedge_star,wedge_star,
    l2_opNorm_conjTranspose,l2_opNorm_conjTranspose] at h

namespace Side

def rate (out : Side n) (ε : ℝ) (i : ℕ) := exp (out.a i / ε)
def scaleMat (out : Side n) (ε : ℝ) := out.G.dilate (out.rate ε)

theorem valid.scale_det (ho : out.valid ε τ B) : (out.scaleMat ε).det ≠ 0 :=
  Groups.dilate_det ho.1 (fun _ _ => exp_pos _)

theorem valid.Hdet (ho : out.valid ε τ B) : out.H.det ≠ 0 := by
  rw [Groups.det_blocks ho.1 ho.2.2.2.1]
  exact Finset.prod_ne_zero_iff.mpr fun i hi => (ho.2.2.2.2 i (Finset.mem_range.mp hi)).1

theorem valid.Vdet (ho : out.valid ε τ B) : (out.V ε).det ≠ 0 := det_prod ho.scale_det ho.Hdet
theorem valid.Tbound (ho : out.valid ε τ B) : invBound out.T B := ho.2.2.1

theorem valid.Vcomm (ho : out.valid ε τ B) : out.V ε = out.H * out.scaleMat ε :=
  Groups.dilate_comm ho.2.2.2.1 (out.rate ε)

theorem valid.Hbound (ho : out.valid ε τ B) : invBound out.H (matrixCost n * exp (τ/ε)) := by
  have hd := ho.2.2.2.1
  refine ⟨ho.Hdet,Groups.diag_bound ho.1 hd (exp_pos _).le fun i hi =>
    (ho.2.2.2.2 i hi).2.1,Groups.diag_bound ho.1 (Groups.diag_inv hd ho.Hdet) (exp_pos _).le ?_⟩
  intro i hi
  rw [← Groups.block_inv hd ho.Hdet]
  exact (ho.2.2.2.2 i hi).2.2

def overhead (n : ℕ) (B : ℝ) := B*matrixCost n + 1

theorem strip (he : 0 < ε) (ht : ε ≤ τ) (hb : 0 < B) :
    B*(matrixCost n * exp (τ/ε)) ≤ exp (overhead n B*τ/ε) := by
  have hp := matrixCost_pos n
  rw [← mul_assoc,overhead,add_mul,add_div,one_mul,exp_add]
  refine mul_le_mul_of_nonneg_right ((le_exp_above _).trans (exp_le_exp.mpr ?_)) (exp_pos _).le
  exact (le_div_iff₀ he).mpr (mul_le_mul_of_nonneg_left ht (by positivity))

theorem valid.TH (ho : out.valid ε τ B) (he : 0 < ε) (ht : ε ≤ τ) (hb : 0 < B) :
    invBound (out.T*out.H) (exp (overhead n B*τ/ε)) :=
  (ho.Tbound.mul ho.Hbound).mono (strip he ht hb)

theorem valid.HT (ho : out.valid ε τ B) (he : 0 < ε) (ht : ε ≤ τ) (hb : 0 < B) :
    invBound (out.H*out.T) (exp (overhead n B*τ/ε)) :=
  (ho.Hbound.mul ho.Tbound).mono (by rw [mul_comm];exact strip he ht hb)

theorem valid.incoming_ne (ho : out.valid ε τ B) (hv : v ≠ 0) :
    out.incident ε v ≠ 0 := Spectral.act_nonzero (det_prod ho.Vdet ho.Tbound.1) hv

end Side
end Crossing

