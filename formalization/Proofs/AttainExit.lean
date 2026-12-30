module

public import Proofs.EnvelopeBounds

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

/-- Clip negative actions to zero. This keeps all losses finite and realizes
the desired zero of the maximum, also when the first cut already has full rank. -/
def desired (P : Passage n k) (x : ℝ) (i : ℕ) : EReal := ↑(max (P.action i x) 0)

namespace bounded
variable {H z : ℝ} (hp : P.bounded M g)
include hp

theorem desired_decreases (hx : x ∈ P.exitInterval) : decreasingLosses P.starIndex (P.desired x) := by
  have hx' := (hp.endpoint_pos ((Nat.zero_le _).trans_lt hp.star_lt)).le.trans hx.1
  have ha := (hp.action_mono hp.star_lt hx' hx.2).trans_eq (hp.endpoint_action hp.star_lt)
  refine ⟨by rw [desired,max_eq_right ha,EReal.coe_zero],?_⟩
  intro i hi
  refine ⟨by rw [desired,← EReal.coe_zero,EReal.coe_le_coe_iff];exact le_max_right _ _,?_⟩
  intro j hj
  rw [desired,desired,EReal.coe_le_coe_iff]
  exact max_le_max (hp.action_anti (hi.trans_lt hp.star_lt) hj x) le_rfl

theorem desired_level (hx : x ∈ P.exitInterval)
    (hw : realizesLosses P.starIndex (P.desired x) (P.losses l v) a)
    (hy : P.dominates l v x y) : |y| ≤ a := by
  have hu (i) (hi : i ≤ P.starIndex) :
      finiteError (P.losses l v i) (max (P.action i x) 0) a := by
    rcases hw i hi with ⟨h,_⟩|⟨u,w,h,hw',he⟩
    · exact (EReal.coe_ne_top _ h).elim
    obtain rfl := EReal.coe_injective h
    exact ⟨w,hw',he⟩
  have hi : 0 < P.G.count := (Nat.zero_le _).trans_lt hp.star_lt
  have ha := (hp.endpoint_action hi).ge.trans (hp.action_mono hi (hp.endpoint_pos hi).le hx.1)
  refine abs_le.mpr ⟨?_,?_⟩
  · obtain ⟨w,hw',he⟩ := hu 0 (Nat.zero_le _)
    rw [max_eq_left ha] at he
    linarith [(abs_le.mp he).2,hy.2 _ (Nat.zero_le _) _ hw']
  obtain ⟨i,hij,w,hw',rfl⟩ := hy.1
  obtain ⟨w',hw'',he⟩ := hu i hij
  obtain rfl := EReal.coe_injective (hw'.symm.trans hw'')
  linarith [(abs_le.mp he).1,le_max_left (P.action i x) 0]

theorem attain_exit (hx : x ∈ P.exitInterval) (hd : P.connector.det ≠ 0)
    (he : P.firstEnvelope l b 1 H) (hr : P.realizes l H)
    (hl : 0 < l) (hh : 1 ≤ log l) (hH : 0 < H) :
    ∃ (v : Vec n) (xe : ℝ), ‖v‖ = 1 ∧ realVec v ∧ supported P.E v ∧ P.hitAt l b v xe ∧
      |xe-x| ≤ H*(log l/l)+(H/l)/(g*x/2) := by
  obtain ⟨v,hv',hv,hE,hw⟩ := hr _ (hp.desired_decreases hx)
  obtain ⟨xe,z,hxe,hz,ht,hf⟩ := he v hv (by rw [hE.norm_restrict,hv])
  have hL := hp.losses_valid hd hl hv
  obtain ⟨y,hy,_⟩ := hp.loss_max hL hf x
  have hx' := (hp.endpoint_pos ((Nat.zero_le _).trans_lt hp.star_lt)).trans_le hx.1
  have hd' := hp.locate le_rfl hx' hy (hp.desired_level hx hw hy) hL hz
  refine ⟨v,xe,hv,hv',hE,hxe,(abs_sub_le _ z _).trans (add_le_add ?_ ?_)⟩
  · exact ht.trans (mul_le_mul_of_nonneg_left (P.tau_bounds hl hh).2 hH.le)
  rwa [abs_sub_comm]

end bounded
end Passage
end Crossing
