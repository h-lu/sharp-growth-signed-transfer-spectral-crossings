module

public import Proofs.GapIntegrals

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}

open Real BlockFlows

theorem Groups.valid.largest_mem (h : G.valid) : G.largest ∈ Icc 1 n :=
  ⟨(h.size_pos h.1).trans_le (Groups.size_largest h.1),G.largest_le⟩

theorem Terminal.delta_eq (h : T.G.valid) : T.Δ = scale T.G.largest 1 T.ε := by
  have hm := h.largest_mem.1
  rcases hm.eq_or_lt with he | hl
  · rw [Terminal.Δ,← he,scale_of_simple];simp
  rw [Terminal.Δ,ite_eq_right hl.ne',scale,theta,ite_eq_right hl.ne',
    min_eq_left (one_div_le_one_div_of_le (by positivity) (by linarith))]

namespace Terminal.data
variable (h : T.data M L g F H₀)
include h

theorem blockEstimate (he : positiveTime T.ε) (hm : m ∈ Icc 1 n)
    (hcap : T.G.largest ≤ m ∨ ∀ y ∈ Icc T.c T.b, diskCap m ρ (T.A y))
    (hu : uniform n (baseCost |M| |F|) |L| ρ (errCost n F H₀) C T.ε) :
    bands T.G T.A T.V T.c T.b T.ε (C*scale m 1 T.ε) := by
  apply BlockFlows.bound h.sep h.frame hm hcap hu h.errorCont (fun _ ht => h.errorBound he ht)
  · intro y _
    rw [errorPath,Groups.diag_smul,Groups.diag_diag]
  exact fun _ ht _ hx => h.Vratio ht hx

theorem bands_rough (he : positiveTime T.ε)
    (hu : uniform n (baseCost |M| |F|) |L| 1 (errCost n F H₀) C T.ε) :
    bands T.G T.A T.V T.c T.b T.ε (C*T.Δ) := by
  rw [delta_eq h.sep.groups]
  exact h.blockEstimate he h.sep.groups.largest_mem (.inl le_rfl) hu

theorem bands_fine (he : positiveTime T.ε) (hs : simplePairs T.G T.A T.c T.b M₂ δ)
    (hu : uniform n (baseCost |M| |F|) |L| (δ/3) (errCost n F H₀) C T.ε) :
    bands T.G T.A T.V T.c T.b T.ε (C*T.ε) := by
  have hcap (y) (hy : y ∈ Icc T.c T.b) := diskCap.simple hs.1 (hs.2.2 _ hy).2.2.1
  simpa [scale_of_simple] using
    h.blockEstimate he (m := 1) ⟨le_rfl,h.sep.groups.dim_pos⟩ (.inr hcap) hu

theorem chi_bands (he : 0 < T.ε) (hv : bands T.G T.A T.V T.c T.b T.ε K)
    (hx : x ∈ Icc T.c T.b) (hi : i < T.G.last) :
    T.χ i x ≤ (matrixCost n)^2 * exp ((-T.gaps i x + 2*K)/T.ε) := by
  have hg := h.sep.groups
  have ht := left_mem_Icc.mpr h.sep.cb.le
  have hu := hv T.c ht x hx
  simp only [h.eqs.2.2.1,inv_one,mul_one,one_mul] at hu
  let _ : Nonempty (T.G.tailRows i) := hg.tail_ne hi
  let _ : Nonempty (T.G.headRows i) := hg.head_ne (hi.trans hg.last_lt)
  have htail : ‖rect (T.V x) (T.G.tailRows i) (T.G.tailRows i)‖ ≤ matrixCost n *
      exp ((actionAt T.A (T.G.q i) x T.c+K)/T.ε) := by
    apply rect_diag_bound (h.Vdiag hx) (exp_pos _).le
    intro j hj
    refine (hu _ (hg.group_lt j)).1.trans (exp_le_exp.mpr ?_)
    exact div_le_div_of_nonneg_right
      (add_le_add_left (h.sep.high_le hi (hg.group_lt j) (Groups.mem_tail.mp hj) ht hx) _) he.le
  have hhead : ‖rect (T.V x)⁻¹ (T.G.headRows i) (T.G.headRows i)‖ ≤ matrixCost n *
      exp ((-actionAt T.A (T.G.q i-1) x T.c+K)/T.ε) := by
    apply rect_diag_bound (Groups.diag_inv (h.Vdiag hx) (h.Vdet hx)) (exp_pos _).le
    intro j hj
    refine (hu _ (hg.group_lt j)).2.trans (exp_le_exp.mpr ?_)
    exact div_le_div_of_nonneg_right
      (add_le_add_left (neg_le_neg (h.sep.low_le hi (Groups.mem_head.mp hj) ht hx)) _) he.le
  have := matrixCost_pos n
  unfold Terminal.χ
  dsimp only
  rw [((T.G.head_stable i).invert (h.Vdiag hx) (h.Vdet hx)).2]
  refine (mul_le_mul htail hhead (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← pow_two,← exp_add,← add_div,Terminal.gaps,h.sep.gap_action hi ht hx]
  ring_nf

theorem rough (he : positiveTime T.ε) (_hC : 0 < C)
    (hu : uniform n (baseCost |M| |F|) |L| 1 (errCost n F H₀) C T.ε) :
    T.rough ((matrixCost n)^2+2*C) := by
  intro x hx i hi
  have hD : T.ε ≤ T.Δ := by
    rw [delta_eq h.sep.groups]
    exact eps_le_scale h.sep.groups.largest_mem.1 zero_lt_one he.1 he.2.le
  let D := (matrixCost n)^2
  have hD' : 0 < D := pow_pos (matrixCost_pos _) _
  have he' := he.1
  refine (h.chi_bands he.1 (h.bands_rough he hu) hx hi).trans ?_
  rw [← log_le_iff_le_exp (mul_pos hD' (exp_pos _)),log_mul hD'.ne' (exp_pos _).ne',log_exp]
  apply le_of_mul_le_mul_right _ he'
  rw [add_mul,div_mul_cancel₀ _ he'.ne',div_mul_cancel₀ _ he'.ne']
  have hh := mul_le_mul_of_nonneg_right ((log_le_sub_one_of_pos hD').trans (by linarith : D-1 ≤ D)) he'.le
  have hh' := mul_le_mul_of_nonneg_left hD hD'.le
  unfold D at *
  linarith

theorem fine (he : positiveTime T.ε) (hs : simplePairs T.G T.A T.c T.b M₂ δ)
    (hu : uniform n (baseCost |M| |F|) |L| (δ/3) (errCost n F H₀) C T.ε) :
    T.fine ((matrixCost n)^2*exp (2*C)) := by
  intro x hx i hi
  refine (h.chi_bands he.1 (h.bands_fine he hs hu) hx hi).trans_eq ?_
  rw [mul_assoc,← exp_add]
  have := he.1
  congr 2
  field_simp
  ring

end Terminal.data


theorem terminalBounds (n : ℕ) (M L F H₀ : ℝ) (hr : 0 < ρ) :
    ∃ C > (0:ℝ), nearZero fun ε => positiveTime ε ∧
      uniform n (baseCost |M| |F|) |L| ρ (errCost n F H₀) C ε := by
  obtain ⟨C,hC,hc⟩ := uniform_estimate n (baseCost_pos M F) (abs_nonneg L) hr (errCost_pos n F H₀)
  refine ⟨C,hC,?_⟩
  unfold nearZero at *
  filter_upwards [near_pos,eps_tends.eventually_lt_const zero_lt_one,hc] with ε he he' h
  exact ⟨⟨he,he'⟩,h⟩

theorem integratedGaps (n : ℕ) (M L g F H₀ : ℝ) :
    (∃ C > (0 : ℝ), nearZero fun ε =>
      ∀ T : Terminal n, T.ε = ε → T.data M L g F H₀ → T.rough C) ∧
    ∀ M₂ δ : ℝ, ∃ C > (0 : ℝ), nearZero fun ε =>
      ∀ T : Terminal n, T.ε = ε → T.data M L g F H₀ →
        simplePairs T.G T.A T.c T.b M₂ δ → T.fine C := by
  constructor
  · obtain ⟨C,hC,h⟩ := terminalBounds n M L F H₀ zero_lt_one
    exact ⟨(matrixCost n)^2+2*C,by positivity,h.mono fun _ hh T hT hd =>
      hd.rough (hT ▸ hh.1) hC (hT ▸ hh.2)⟩
  intro M₂ δ
  by_cases hd : 0 < δ
  · obtain ⟨C,hC,h⟩ := terminalBounds n M L F H₀ (div_pos hd (by norm_num : (0:ℝ) < 3))
    have := matrixCost_pos n
    exact ⟨(matrixCost n)^2*exp (2*C),by positivity,h.mono fun _ hh T hT ha hs =>
      ha.fine (hT ▸ hh.1) hs (hT ▸ hh.2)⟩
  exact ⟨1,zero_lt_one,Eventually.of_forall fun _ _ _ _ hs => False.elim (hd hs.1)⟩

end Crossing
