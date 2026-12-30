module

public import Proofs.PairFrame
public import Proofs.Margins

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
variable {σ C₀ C₁ D R s r κ : ℝ}
variable {l j₁ j₂ : Fin n}
open BlockFlows

theorem labels_of_diag {Z : Mat n} (h : ∀ i j, i ≠ j → Z i j = 0) :
    labels Z (fun k => Z k k) := by
  have he : Matrix.diagonal (fun k => Z k k) = Z := by
    ext i j
    by_cases hij : i = j
    · subst j; exact diagonal_apply_eq ..
    rw [diagonal_apply_ne _ hij,h _ _ hij]
  exact (labels_diagonal _).trans (congrArg roots he)

theorem Spectral.shape.common (h : shape G Z) (hi : i < G.count)
    (h₁ : (G.before i).card ≤ j) (h₂ : j < G.q i) :
    alpha Z j = alpha Z (G.q i-1) := by
  have := G.q_eq i
  rcases h _ hi with hv|⟨hv,he⟩
  · rw [show j = G.q i-1 by omega]
  rcases (show j = G.q i-1 ∨ j = G.q i-2 by omega) with rfl|rfl
  · rfl
  exact he.symm

namespace Terminal.data
variable (h : T.data M L g F H₀) (hs : simplePairs T.G T.A T.c T.b M₂ δ)
  (hp : eigenFrame T.G T.A T.P T.c T.b F)
include h hs

omit h in
theorem common (hx : x ∈ Icc T.c T.b) (hi : i < T.G.count)
    (h₁ : (T.G.before i).card ≤ j) (h₂ : j < T.G.q i) : alpha (T.A x) j = T.ν i x :=
  Spectral.shape.common (hs.2.2 x hx).2.2.2 hi h₁ h₂

theorem coord_nu (hx : x ∈ Icc T.c T.b) (l : Fin n) :
    alpha (T.A x) l = T.ν (T.G.group l) x := by
  obtain ⟨h₁,h₂⟩ := (h.sep.groups.part_eq _ l).mp (rfl : T.G.group l = T.G.group l)
  exact common hs hx (h.sep.groups.group_lt _) h₁ h₂

theorem high_low (ht : t ∈ Icc T.c T.b) (hx : x ∈ Icc t T.b) (hi : i < T.G.count) :
    high T.G T.A i x t = low T.G T.A i x t := by
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hx.1] at hy
  exact common hs ⟨ht.1.trans hy.1,hy.2.trans hx.2⟩ hi le_rfl
    (by rw [Groups.q_eq];exact Nat.lt_add_of_pos_right (h.sep.groups.size_pos hi))

include hp

omit hs in
theorem lambda_labels (hx : x ∈ Icc T.c T.b) :
    labels (T.A x) (fun l => T.Λ x l l) :=
  (labels_of_diag (hp.2.2 x hx).2.1).trans (roots_conjugated (h.frame.det hx))

theorem lambda_sep (hx : x ∈ Icc T.c T.b) (hl : j₁ ≠ j₂) :
    δ ≤ ‖T.Λ x j₁ j₁ - T.Λ x j₂ j₂‖ := by
  have hr := h.lambda_labels hp hx
  have ht : Spectral.simple (T.A x) δ := (hs.2.2 x hx).2.2.1
  exact (ht _ (hr.mem j₁)).2 _ (hr.mem j₂) (fun e => hl (ht.inj hr e))

theorem lambda_re (hx : x ∈ Icc T.c T.b) (l : Fin n) :
    (T.Λ x l l).re = T.ν (T.G.group l) x := by
  let i := T.G.group l
  let I := T.G.part i
  let v : I := ⟨l,Groups.mem_part.mpr rfl⟩
  have ha : ∀ k j, k ≠ j → (takeMat I (T.Λ x)) k j = 0 := by
    intro k j hkj
    exact (hp.2.2 x hx).2.1 _ _ (fun e => hkj (I.equivFin.symm.injective (Subtype.ext e)))
  have hv := (labels_of_diag ha).mem (I.equivFin v)
  simp only [takeMat_apply,submatrix_apply,Equiv.symm_apply_apply] at hv
  obtain ⟨k,hk⟩ := Spectral.root_index hv
  have hi := h.sep.groups.group_lt l
  have hk' : k.val < T.G.size i := k.isLt
  refine hk.symm.trans ((h.frame.alpha hi hx hk').trans (common hs hx hi
    (Nat.le_add_right ..) ?_))
  rw [Groups.q_eq]
  exact Nat.add_lt_add_left hk' _

end Terminal.data
end Crossing

