module

public import Proofs.LossControl

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {W : ℕ → ℝ} {o : Gauge} {Z : Mat n}
open Real Matrix Replacement

namespace Terminal.data
variable (h : T.data M L g F H₀)
include h

theorem bound_cut (hs : H₀*T.ε ≤ 1/2)
    (hh : T.controlled o W C) (hx : x ∈ Icc T.c T.b) (hi : i < T.G.count) (hj : j < i) :
    let V := block T.G (T.V x)
    let part := fun Z => rect Z (T.G.part i) (T.G.part j)
    let Lx := lowerFactor T.G T.X
    ‖V i * part Lx * (V j)⁻¹‖ ≤ overhead n * C * T.load o W j * T.χ j x ∧
    ‖V i * part Lx⁻¹ * (V j)⁻¹‖ ≤ overhead n * C * T.load o W (i-1) * T.χ (i-1) x := by
  have hk : i-1 < T.G.last := by unfold Groups.last; omega
  have ha : j ≤ i-1 := by omega
  have fl := scaled_block h.sep.groups (h.Vdiag hx) (h.Vdet hx) hi le_rfl hj
    (lower_norm h.sep.groups (h.invertX hs) hj)
  have fr := scaled_block h.sep.groups (h.Vdiag hx) (h.Vdet hx) hi ha (by omega)
    (upper_norm h.sep.groups (h.invertX hs) hj)
  refine ⟨fl.trans ?_,fr.trans ?_⟩
  · rw [mul_assoc (overhead n) C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hh _ (ha.trans_lt hk)) (overhead_pos n).le)
      (h.chiPos (ha.trans_lt hk) hx).le
  rw [mul_assoc (overhead n) C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hh _ hk) (overhead_pos n).le)
    (h.chiPos hk hx).le

end Terminal.data

namespace Support
open Terminal.data
theorem twoCuts (n : ℕ) (M L g F H₀ : ℝ) :
    ∃ C cₛ : ℝ, 0 < C ∧ 0 < cₛ ∧ nearZero fun ε =>
    ∀ T : Terminal n, T.ε = ε → T.data M L g F H₀ → ∀ W, T.majorizes W →
    ∀ h : Gauge, T.pass h W cₛ → ∀ x ∈ Icc T.c T.b,
      let D := fun i y => ‖(rect (T.V y) (T.G.headRows i) (T.G.headRows i)).det‖
      let factor := fun i => Real.exp (T.loss h W i / ε)
      let Lx := lowerFactor T.G T.X
      (T.G.cuts fun j =>
        let w := prefixVolume T.X (T.G.headRows j)
        |Real.log (D j x) - (S T.A (T.G.q j) x T.c/ε -
          (∫ t in T.c..x, T.leadingTrace j t))| ≤ C*ε ∧
        T.measured .selected (T.Ux T.b) j = D j T.b * w ∧
        vol (T.G.q j) T.X / w ≤ C * factor j) ∧
      ∀ i < T.G.count, ∀ j < i,
        let V := block T.G (T.V x)
        let part := fun Z => rect Z (T.G.part i) (T.G.part j)
        ‖V i * part Lx * (V j)⁻¹‖ ≤ C * factor j * T.χ j x ∧
        ‖V i * part Lx⁻¹ * (V j)⁻¹‖ ≤ C * factor (i-1) * T.χ (i-1) x := by
  obtain ⟨K,μ,s,hK,_,hs,h⟩ := terminal_control n M L g F H₀
  let C := max (traceCost n F L H₀) (max K (overhead n * K))
  have hk : K ≤ C := le_max_of_le_right (le_max_left ..)
  have ho : overhead n * K ≤ C := le_max_of_le_right (le_max_right ..)
  refine ⟨C,s,one_pos.trans_le (hK.trans hk),hs,?_⟩
  unfold nearZero at *
  filter_upwards [h] with ε he
  intro T ht hd W hw o hp x hx
  subst ε
  have hh := ((he.2.2 T rfl hd).2.2 W hw o).2 hp
  constructor
  · intro i hi
    have hi' : i < T.G.count := hi.trans_le (Nat.sub_le _ _)
    exact ⟨(hd.logD_error he.1.1 hi' hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) he.1.1.le),
      hd.selected he.1.1 he.2.1 i,hh.mono hk i hi⟩
  intro i hi j hj
  have hb := hd.bound_cut he.2.1 hh hx hi hj
  have hm (l : ℕ) : overhead n * K * T.load o W l * T.χ l x ≤ C * T.load o W l * T.χ l x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ho (T.load_pos _ _ _).le)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact ⟨hb.1.trans (hm _),hb.2.trans (hm _)⟩
end Support
end Crossing

