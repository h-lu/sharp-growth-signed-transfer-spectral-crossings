module

public import Proofs.InitialBounds
public import Proofs.Aligned

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Spectral
open Volterra
variable {n : ℕ} {ι : Type} [DecidableEq ι] {J : Finset ι}
  {Q : ι → Mat n → Mat n} {i j : ι} {a b c g x t M L F K M₂ : ℝ}
  {S : Set (Mat n)} {A P B : Path n} {Y X : Mat n}


theorem frames {D : ι → Mat n} {H : Mat n → Prop}
    (hs : IsCompact S) (hq : ∀ Y ∈ S, splitting J Q Y) (hd : orthogonal J D)
    (hX : ∀ Y ∈ S, ∃ X, compatible J Q D Y X ∧ X.det ≠ 0 ∧ H X)
    (hh : ∀ Y ∈ S, ∀ X, H X → H (rebase J Q D X Y)) (M M₂ L : ℝ) :
    ∃ F > (0:ℝ), ∀ (A : Path n) (c b : ℝ), c < b → b-c ≤ L →
      ContDiffOn ℝ 1 A (Icc c b) → (∀ x ∈ Icc c b, A x ∈ S ∧ ‖diffAt A c b x‖ ≤ M) →
      ∃ X, H X ∧
      let P := moved (driver J Q A c b) c X
      bounded P c b F ∧ (∀ x ∈ Icc c b, compatible J Q D (A x) (P x)) ∧
      (second A c b M₂ → second P c b F) := by
  obtain ⟨R,hR,hr⟩ := uniform_seeds hs hq hd hX hh
  obtain ⟨K,hK,hk⟩ := driver_bound hs hq M M₂
  refine ⟨_,cost_pos hK hR L,?_⟩
  intro A c b hcb hL ha h
  have hw : ∀ x ∈ Icc c b, splitting J Q (A x) := fun x hx => hq _ (h x hx).1
  obtain ⟨X,hj,hdet,hH,h₁,h₂⟩ := hr _ (h _ (left_mem_Icc.mpr hcb.le)).1
  obtain ⟨h₃,h₄⟩ := hk A c b hcb ha h
  obtain ⟨hp,hp'⟩ := moved_bound hcb (driver_cont hcb ha hw) hL hK h₃ hR hdet h₁ h₂
  exact ⟨X,hH,hp,fun _ hx _ hi => moved_aligned hcb ha hw hx hj hi,
    fun h₂' => hp' (h₄ h₂').1 (h₄ h₂').2⟩

theorem valid_finite (n : ℕ) : Finite {G : Groups n // G.valid} := by
  let f : {G : Groups n // G.valid} → Fin (n+1) × (Fin n → Fin n) := fun G =>
    (⟨G.val.count,Nat.lt_succ_of_le G.property.count_le⟩, fun i =>
      ⟨G.val.group i,(G.property.group_lt i).trans_le G.property.count_le⟩)
  apply Finite.of_injective f
  rintro ⟨⟨p,g⟩,h⟩ ⟨⟨q,h'⟩,h₂⟩ he
  have hc : p = q := congrArg (fun x => x.1.val) he
  have hg : g = h' := funext fun i => congrArg (fun x => (x.2 i).val) he
  subst q h'
  rfl

theorem uniform_groups {p : Groups n → ℝ → Prop}
    (hp : ∀ G, G.valid → ∃ F > (0:ℝ), p G F)
    (hm : ∀ G F K, F ≤ K → p G F → p G K) :
    ∃ F > (0:ℝ), ∀ G, G.valid → p G F := by
  let _ := valid_finite n
  choose F hF h using fun G : {G : Groups n // G.valid} => hp G.val G.property
  obtain ⟨K,hK⟩ := (finite_range F).exists_le
  exact ⟨max 1 K,lt_max_of_lt_left zero_lt_one,fun G hg =>
    hm _ _ _ (le_max_of_le_right (hK _ (mem_range_self (f := F) ⟨G,hg⟩))) (h ⟨G,hg⟩)⟩

variable {G : Groups n}

def region (G : Groups n) (M g : ℝ) : Set (Mat n) :=
  Metric.closedBall 0 M ∩ {Y | gapBound G Y g}

theorem compact_region (hG : G.valid) (M g : ℝ) : IsCompact (region G M g) := by
  refine (isCompact_closedBall _ _).inter_right ?_
  unfold gapBound Groups.cuts
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun hi => ?_
  have ht := hG.q_lt hi
  exact isClosed_le continuous_const ((continuous_alpha (show G.q i-1 < n by omega)).sub
    (continuous_alpha ht))

def grouped (G : Groups n) (i : ℕ) (Y : Mat n) := bands G Y i

theorem group_splitting (hG : G.valid) (hg : 0 < g) (hs : gapBound G Y g) :
    splitting (Finset.range G.count) (grouped G) Y := by
  refine ⟨fun i _ => bands_smooth hG hg hs i,
    total _ _ _ (fun z hz => covers hG hg hs hz),?_⟩
  intro i hi j hj
  split
  next h => subst j; exact idem _ _
  next h =>
    apply disjoint
    intro z hz hi' hj'
    exact h ((covers hG hg hs hz).unique ⟨hi,hi'⟩ ⟨hj,hj'⟩)

theorem group_orthogonal (G : Groups n) : orthogonal (Finset.range G.count) (mask G) := by
  intro i _ j _
  ext k l
  rw [mask,mask,Matrix.diagonal_mul]
  by_cases he : i = j
  · subst j
    by_cases hk : G.group k = i <;> by_cases hl : k = l <;> simp [hk,hl]
  rw [ite_eq_right he, Matrix.zero_apply]
  by_cases hk : G.group k = i
  · by_cases hl : k = l
    · subst l; simp [hk,he]
    simp [hl]
  simp [hk]

theorem compatible_iff :
    compatible (Finset.range G.count) (grouped G) (mask G) Y X ↔ aligned G Y X := by
  simp only [compatible,Finset.mem_range,grouped,aligned]

end Spectral
end Crossing

