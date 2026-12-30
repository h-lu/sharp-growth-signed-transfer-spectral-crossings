module

public import Proofs.ApplyError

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

namespace ExpScale
open Tail Whole
variable {ι : Type} {S : ExpScale ι} {a : ι → ℝ} {A : ι → Path n} {P : ι → Passage n k}

theorem all_errors [NeZero n] (hd : S.diverges)
    (hb : 1 < b) (hx : 0 < x₀) (hs : 0 < σ) (hC : 1 ≤ C)
    (hσ : ∀ᶠ z in S.along, (P z).σ = σ) (hu : ∀ᶠ z in S.along, a z ∈ Icc x₀ b)
    (hp : ∀ᶠ z in S.along, (P z).bounded M g) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ z in S.along, (P z).differentiableError (S.size z) (a z) C c := by
  have ha : S.moderate a := by
    apply moderate.bounded (K := b)
    filter_upwards [hu] with z hz
    rw [Real.norm_of_nonneg (hx.le.trans hz.1)]; exact hz.2
  have h₁ := flight_close hd (grows.const a 2 S.size_grows) (fun _ => rfl)
    (grows.id ha) hx hs hσ hu hp
  have h₂ := flight_close hd (grows.id S.size_grows) (fun _ => rfl)
    (grows.const S.size 2 ha) hx hs hσ hu hp
  have hx' : ∀ᶠ z in S.along, ((P z).exact (S.size z) (a z)).det ≠ 0 :=
    Eventually.of_forall fun i => Whole.det ((P i).cont_A _) _ _ _
  have hi := inverse_flight S hb hx hs hσ hu hp hd
  filter_upwards [h₁.2.explicit hC,h₂.2.explicit hC,compound_error h₁ hd hC hx' hi,
    compound_error h₂ hd hC hx' hi] with c hc₁ hc₂ hw₁ hw₂
  filter_upwards [hc₁,hc₂,hw₁,hw₂] with z hz₁ hz₂ hv₁ hv₂
  refine ⟨hz₁.1,hz₂.1,fun i hi => ⟨hz₁.2 i hi,hz₂.2 i hi⟩,?_⟩
  intro j hj
  obtain ⟨hd₁,ha₁⟩ := hv₁ j hj
  obtain ⟨hd₂,ha₂⟩ := hv₂ j hj
  exact ⟨hd₁,hd₂,fun i hi => ⟨(ha₁ i hi).1,(ha₂ i hi).1,fun v =>
    ⟨(ha₁ i hi).2 v,(ha₂ i hi).2 v⟩⟩⟩

end ExpScale

namespace Passage

abbrev Sample (n k : ℕ) := ℝ × Passage n k × ℝ

def regime (n k : ℕ) (M g σ x₀ b : ℝ) : ExpScale (Sample n k) where
  along := Filter.comap Prod.fst atTop ⊓ 𝓟 {z : Sample n k |
    z.2.1.bounded M g ∧ z.2.1.σ = σ ∧ z.2.2 ∈ Icc x₀ b}
  size := Prod.fst
  one := (eventually_comap.mpr ((eventually_ge_atTop (1:ℝ)).mono fun _ h z hz =>
    (show (1:ℝ) ≤ z.1 from hz.symm ▸ h))).filter_mono inf_le_left

theorem regime_iff {Q : Sample n k → Prop} :
    (∀ᶠ z in (regime n k M g σ x₀ b).along, Q z) ↔
    ∀ᶠ l in atTop, ∀ P : Passage n k, P.bounded M g → P.σ = σ → ∀ x ∈ Icc x₀ b, Q (l,P,x) := by
  rw [regime,eventually_inf_principal,eventually_comap]
  constructor
  · exact fun h => h.mono fun l hl P hp hs x hx => hl (l,P,x) rfl ⟨hp,hs,hx⟩
  intro h
  filter_upwards [h] with l hl z hz hu
  rw [← hz] at hl
  exact hl z.2.1 hu.1 hu.2.1 z.2.2 hu.2.2

theorem regime_diverges : (regime n k M g σ x₀ b).diverges :=
  (tendsto_comap.mono_left inf_le_left)

theorem error_uniform (n k : ℕ) (M g : ℝ) (hb : 1 < b) (hx : 0 < x₀)
    (hs : 0 < σ) (hC : 1 ≤ C) :
    ∃ c > (0:ℝ), ∀ᶠ l in atTop, ∀ P : Passage n k, P.bounded M g → P.σ = σ →
      ∀ x ∈ Icc x₀ b, P.differentiableError l x C c := by
  by_cases hn : n = 0
  · refine ⟨1,one_pos,Eventually.of_forall fun _ P hp => ?_⟩
    exact False.elim (hp.1.1.dim_pos.ne' hn)
  let _ : NeZero n := ⟨hn⟩
  let S := regime n k M g σ x₀ b
  have h := ExpScale.all_errors (P := fun z : Sample n k => z.2.1) (a := fun z => z.2.2)
    (S := S) (M := M) (g := g) regime_diverges hb hx hs hC
    (regime_iff.mpr (Eventually.of_forall fun _ _ _ h _ _ => h))
    (regime_iff.mpr (Eventually.of_forall fun _ _ _ _ _ h => h))
    (regime_iff.mpr (Eventually.of_forall fun _ _ h _ _ _ => h))
  obtain ⟨c,hc,hh⟩ := ((show ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c from self_mem_nhdsWithin).and h).exists
  exact ⟨c,hc,regime_iff.mp hh⟩

end Passage
end Crossing

