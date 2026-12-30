module

public import Proofs.FirstEnvelope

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
variable {z H : ℝ}

theorem hitAt.unique (h : P.hitAt l b v x) (h' : P.hitAt l b v y) : x = y := by
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · exact ((h'.2.2 x ⟨h.1.1,hxy⟩).ne h.2.1).elim
  · exact hxy
  exact ((h.2.2 y ⟨h'.1.1,hxy⟩).ne h'.2.1).elim

namespace bounded
variable (hp : P.bounded M g)
include hp

theorem endpoint_pos (hi : i < P.G.count) : 0 < P.endpoint i :=
  sqrt_pos.mpr (div_pos (hp.pos hp.groups.last_lt) (hp.pos hi))

theorem endpoint_sq (hi : i < P.G.count) : (P.endpoint i)^2 = P.γ P.G.last / P.γ i :=
  sq_sqrt (div_pos (hp.pos hp.groups.last_lt) (hp.pos hi)).le

theorem endpoint_action (hi : i < P.G.count) : P.action i (P.endpoint i) = 0 := by
  rw [action,hp.endpoint_sq hi,mul_div_cancel₀ _ (hp.pos hi).ne',sub_self,zero_div]

theorem endpoint_one (hi : i ≤ P.G.last) : P.endpoint i ≤ 1 := by
  rw [endpoint,sqrt_le_iff,one_pow,div_le_iff₀ (hp.pos (hi.trans_lt hp.groups.last_lt)),one_mul]
  exact ⟨zero_le_one,hp.anti hp.groups.last_lt hi⟩

theorem action_anti (hj : j < P.G.count) (hij : i ≤ j) (x : ℝ) :
    P.action j x ≤ P.action i x := by
  unfold action
  gcongr
  exact hp.anti hj hij

theorem action_mono (hi : i < P.G.count) (hx : 0 ≤ x) (hxy : x ≤ y) :
    P.action i x ≤ P.action i y := by
  have := hp.pos hi
  unfold action
  gcongr

theorem losses_valid (hd : P.connector.det ≠ 0) (hl : 0 < l) (hv : ‖v‖ = 1) :
    decreasingLosses P.G.last (P.losses l v) := by
  have hn := norm_ne_zero_iff.mp (show ‖v‖ ≠ 0 by rw [hv]; norm_num)
  exact loss_decreasing hp.groups hd (one_div_pos.mpr hl)
    (Spectral.act_nonzero (P.free_det _) hn)

theorem envelope_bounds (hL : decreasingLosses P.G.last (P.losses l v))
    (hz : P.envelope l v z) (hf : finiteError (P.losses l v P.starIndex) 0 a) :
    P.endpoint 0 ≤ z ∧ z ≤ √((P.γ P.G.last+2*a)/P.γ P.starIndex) := by
  constructor
  · obtain ⟨i,hi,u,hu,rfl⟩ := hz.1
    have hn := (hL.2 i (hi.trans hp.star_le)).1
    rw [hu,← EReal.coe_zero,EReal.coe_le_coe_iff] at hn
    have hi' := hi.trans_lt hp.star_lt
    apply sqrt_le_sqrt
    apply le_trans (div_le_div_of_nonneg_left (hp.pos hp.groups.last_lt).le (hp.pos hi')
      (hp.anti hi' (Nat.zero_le _)))
    exact div_le_div_of_nonneg_right (by linarith) (hp.pos hi').le
  obtain ⟨w,hw,hwa⟩ := hf
  rw [sub_zero] at hwa
  apply le_trans (b := √((P.γ P.G.last+2*w)/P.γ P.starIndex))
  · exact hz.2 ⟨_,le_rfl,w,hw,rfl⟩
  apply sqrt_le_sqrt
  exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hwa).2]) (hp.pos hp.star_lt).le

theorem hit_bounds (hd : P.connector.det ≠ 0) (he : P.firstEnvelope l b c H)
    (hl : 0 < l) (hh : 1 ≤ log l) (hH : 0 < H) (hv : ‖v‖ = 1)
    (hE : c ≤ ‖restrictVec v P.E‖) (hx : P.hitAt l b v x) :
    P.endpoint 0 - H*(log l/l) ≤ x ∧
    x ≤ √((P.γ P.G.last+2*(H/l))/P.γ P.starIndex) + H*(log l/l) := by
  obtain ⟨xe,z,hxe,hz,hw,hf⟩ := he v hv hE
  obtain rfl := hx.unique hxe
  obtain ⟨h₁,h₂⟩ := hp.envelope_bounds (hp.losses_valid hd hl hv) hz hf
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hw.trans (mul_le_mul_of_nonneg_left (P.tau_bounds hl hh).2 hH.le))
  constructor <;> linarith

end bounded
end Passage
end Crossing
