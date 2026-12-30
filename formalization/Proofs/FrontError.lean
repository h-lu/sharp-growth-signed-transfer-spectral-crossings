module

public import Proofs.RecoverVectors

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

theorem det_star {Z : Mat n} (h : Z.det ≠ 0) : Zᴴ.det ≠ 0 := by
  simpa [det_conjTranspose] using h

theorem Groups.pin_last (hg : G.valid) : pin (G.front G.last) = 1 := by
  have hu (k : Index n (G.q G.last)) : k = G.front G.last :=
    index_eq _ _ (fun j => by rw [index_front,hg.all];simp)
  ext a b
  rw [hu a, hu b,pin,diagonal_apply_eq,Pi.single_eq_same,Matrix.one_apply_eq]

namespace Terminal

def pref (T : Terminal n) (i : ℕ) (x : ℝ) :=
  prefixVolume (T.B x)ᴴ (T.G.headRows i) * (T.Dvol i x * prefixVolume T.X (T.G.headRows i))

namespace data

def prefCost (n : ℕ) (F K : ℝ) := frameVol n F ^ 2 * K

theorem prefCost_pos (n : ℕ) (F : ℝ) (hk : 0 < K) : 0 < prefCost n F K :=
  mul_pos (pow_pos (frameVol_pos _ _) _) hk

variable (h : T.data M L g F H₀)
include h

theorem prefPos (hs : H₀*T.ε ≤ 1/2) (hx : x ∈ Icc T.c T.b) (i : ℕ) :
    0 < T.pref i x := mul_pos (prefix_pos (det_star (h.invertB hs hx)) _)
      (mul_pos (h.Dpos i hx) (prefix_pos (h.invertX hs) _))

theorem B_lower (hs : H₀*T.ε ≤ 1/2) (hx : x ∈ Icc T.c T.b) (i : ℕ) :
    1 ≤ prefixVolume (T.B x)ᴴ (T.G.headRows i) * frameVol n F := by
  have hl := prefix_right_ge 1 (det_star (h.invertB hs hx)) (T.G.headRows i)
  rw [prefix_one,Matrix.one_mul,← Matrix.conjTranspose_nonsing_inv,vol,wedge_star,
      Matrix.l2_opNorm_conjTranspose] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (h.B_vol hs hx (T.G.q_le i)).2
    (prefix_pos (det_star (h.invertB hs hx)) _).le)

theorem prefError (he : 0 < T.ε) (hs : H₀*T.ε ≤ 1/2) (hx : x ∈ Icc T.c T.b)
    (hi : i < T.G.count) (hk : 0 < K) (hh : T.controlled o W K) (hq : T.Q o W x ≤ 1) :
    |vol (T.G.q i) (T.Ux x) - T.pref i x| ≤ prefCost n F K * T.Q o W x * T.pref i x := by
  let V := T.V x
  let A := wedge (T.G.q i) (V*T.X)
  let B := wedge (T.G.q i) (T.B x)
  have hp : T.pref i x = ‖B * (pin (T.G.front i) * A)‖ :=
    (Groups.leading (h.Vdiag hx) T.X (T.B x) i).symm
  have hu : vol (T.G.q i) (T.Ux x) = ‖B*A‖ := by
    rw [h.factor he hs hx,Matrix.mul_assoc,vol,wedge_mul]
  have hm := h.Qpos o W hx
  have hn := prefCost_pos n F hk
  have hw := h.prefPos hs hx i
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hi'|hi'
  case inr =>
    change i = T.G.last at hi'
    subst i
    rw [hu,hp,Groups.pin_last h.sep.groups,one_mul,sub_self,abs_zero]
    positivity
  apply le_trans (b := ‖B‖ * (T.Dvol i x * T.χ i x * vol (T.G.q i) T.X))
  · rw [hu,hp]
    apply (abs_norm_sub_norm_le ..).trans
    rw [← mul_sub]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left
      (Groups.remainder h.sep.groups hi' (h.Vdiag hx) (h.Vdet hx) T.X
        ((h.chi_le he hi' hx o W).trans hq)) (norm_nonneg _))
  have hD := h.Dpos i hx
  have hc := h.chiPos hi' hx
  have hw' := prefix_pos (h.invertX hs) (T.G.headRows i)
  have hb : ‖B‖ ≤ frameVol n F := (h.B_vol hs hx (T.G.q_le i)).1
  have ht := (div_le_iff₀ hw').mp (hh _ hi')
  have hf := frameVol_pos n F
  calc
    _ ≤ frameVol n F * (T.Dvol i x * T.χ i x *
        (K * T.load o W i * prefixVolume T.X (T.G.headRows i))) :=
          mul_le_mul hb (mul_le_mul_of_nonneg_left ht (mul_pos hD hc).le)
            (mul_nonneg (mul_pos hD hc).le (norm_nonneg _)) hf.le
    _ = (frameVol n F * K * (T.load o W i * T.χ i x) *
        (T.Dvol i x * prefixVolume T.X (T.G.headRows i))) * 1 := by ring
    _ ≤ (frameVol n F * K * T.Q o W x * (T.Dvol i x * prefixVolume T.X (T.G.headRows i))) *
        (prefixVolume (T.B x)ᴴ (T.G.headRows i) * frameVol n F) :=
      mul_le_mul (by gcongr; exact h.load_le he hi' hx o W) (h.B_lower hs hx i)
        one_pos.le (by positivity)
    _ = _ := by unfold prefCost pref; ring

end data
end Terminal
end Crossing

