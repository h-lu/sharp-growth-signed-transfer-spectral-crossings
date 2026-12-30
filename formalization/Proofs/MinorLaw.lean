module

public import Proofs.PrefixMaximum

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

def entryCost (n : ℕ) : ℝ := 1 + ∑ j ∈ Finset.range (n+1), ‖ofEntries (Index n j) (Index n j)‖

theorem entryCost_one (n : ℕ) : 1 ≤ entryCost n := by
  unfold entryCost
  exact le_add_of_nonneg_right (by positivity)

theorem norm_wedge_entries (X : Mat n) (hj : j ≤ n) (hc : 0 ≤ C)
    (he : ∀ I J : Index n j, ‖wedge j X I J‖ ≤ C) : vol j X ≤ entryCost n * C := by
  have hf : ‖fun i k => wedge j X i k‖ ≤ C :=
    (pi_norm_le_iff_of_nonneg hc).mpr fun i => (pi_norm_le_iff_of_nonneg hc).mpr (he i)
  refine ((ofEntries (Index n j) (Index n j)).le_opNorm _).trans (mul_le_mul ?_ hf
    (norm_nonneg _) (zero_le_one.trans (entryCost_one n)))
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  exact Finset.single_le_sum (fun k _ => norm_nonneg (ofEntries (Index n k) (Index n k)))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

def entryMax (X : Mat n) (ε : ℝ) (j : ℕ) :=
  sSup {z : EReal | ∃ p ∈ (Set.univ : Set (Index n j × Index n j)), z = logWeight ε ‖wedge j X p.1 p.2‖}

theorem entry_law (hj : j ≤ n) (hd : X.det ≠ 0) (he : 0 < ε) :
    finiteError (entryMax X ε j) (ε*log (vol j X)) (entryCost n*ε) := by
  have := index_nonempty hj
  refine finite_maximum (f := fun p : Index n j × Index n j => ‖wedge j X p.1 p.2‖)
    finite_univ univ_nonempty he (vol_pos hd hj) (zero_lt_one.trans_le (entryCost_one _)) ?_ ?_
  · exact fun p _ => ⟨norm_nonneg _,(entry_le _ _ _).trans
      (le_mul_of_one_le_left (vol_pos hd hj).le (entryCost_one n))⟩
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ
    (fun p : Index n j × Index n j => ‖wedge j X p.1 p.2‖) Finset.univ_nonempty
  exact ⟨p,Set.mem_univ _,norm_wedge_entries _ hj (norm_nonneg _) fun i k =>
    hp (i,k) (Finset.mem_univ _)⟩

namespace Side

def center (out inn : Side n) (Z : Mat n) (ε : ℝ) :=
  out.scaleMat ε * Z * inn.scaleMat ε

theorem center_det (ho : out.valid ε τ B) (hi : inn.valid ε τ B) (hz : Z.det ≠ 0) :
    (center out inn Z ε).det ≠ 0 := det_prod (det_prod ho.scale_det hz) hi.scale_det

theorem weight_determinant (out : Side n) (I : Index n j) (ε : ℝ) :
    ∏ k, (out.rate ε (out.G.group (I k)) : ℂ) = (exp (out.weight I / ε) : ℂ) := by
  rw [weight,Finset.sum_div,exp_sum,Complex.ofReal_prod]
  rfl

theorem center_entry (out inn : Side n) (Z : Mat n) (ε : ℝ) (I J : Index n j) :
    ‖wedge j (center out inn Z ε) I J‖ =
      exp ((out.weight I + inn.weight J)/ε) * ‖wedge j Z I J‖ := by
  rw [center,wedge_mul,wedge_mul,scaleMat,scaleMat,Groups.dilate,Groups.dilate,wedge_diagonal,
    wedge_diagonal,mul_diagonal,diagonal_mul,weight_determinant,weight_determinant,
    norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_of_nonneg (exp_pos _).le,add_div,exp_add]
  ring

theorem center_eq (out inn : Side n) (Z : Mat n) (he : 0 < ε) (j : ℕ) :
    minorMax out inn Z ε j = entryMax (center out inn Z ε) ε j := by
  unfold minorMax entryMax
  congr 1
  ext x
  simp only [mem_ofPred_eq,Prod.exists,Set.mem_univ,true_and,center_entry,logWeight_exp he]

def minorCost (n : ℕ) (B : ℝ) := entryCost n + 2 * n * overhead n B

theorem valid.minor_law (ho : out.valid ε τ B) (hi : inn.valid ε τ B)
    (hb : 0 < B) (he : 0 < ε) (ht : ε ≤ τ) (hz : invBound Z B) (hj : j ≤ n) :
    finiteError (minorMax out inn Z ε j) (ε * log (vol j (weighted out inn Z ε)))
      (minorCost n B * τ) := by
  rw [center_eq _ _ _ he]
  have hd := center_det ho hi hz.1
  have hr := hi.HT he ht hb
  have hr' := hr.log_volume_right hd hj
  have hl := ((ho.TH he ht hb).left _).log_volume (det_prod hd hr.1) hj
  have hw : weighted out inn Z ε = out.T*out.H * (center out inn Z ε * (inn.H*inn.T)) := by
    rw [weighted,center,ho.Vcomm]
    change out.T * (out.H * out.scaleMat ε) * Z * (inn.scaleMat ε * inn.H) * inn.T = _
    simp only [Matrix.mul_assoc]
  have hp : 0 ≤ overhead n B := by unfold overhead;have := matrixCost_pos n;positivity
  apply (entry_law hj hd he).change (b := 2 * n * overhead n B * τ)
  · rw [hw,← mul_sub,abs_mul,abs_of_pos he]
    refine (mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans (add_le_add hl hr')) he.le).trans ?_
    calc
      _ = 2 * j * overhead n B * τ := by field_simp;ring
      _ ≤ _ := by have := he.trans_le ht;gcongr
  rw [minorCost,add_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left ht (zero_le_one.trans (entryCost_one n))) _

end Side
end Crossing

