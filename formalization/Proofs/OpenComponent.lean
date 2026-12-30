module

public import Proofs.FixedExits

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

theorem open_component {S : Set ℝ} (hc : c ∈ S) (hlo : a < c) (hhi : c < b)
    (ha : a ∉ S) (hb : b ∉ S) (ho : ∀ x ∈ Ioo a b, x ∈ S → S ∈ 𝓝 x) :
    let I := connectedComponentIn S c
    I = Ioo (sInf I) (sSup I) ∧ a ≤ sInf I ∧ sSup I ≤ b := by
  let I := connectedComponentIn S c
  have hI : IsConnected I := isConnected_connectedComponentIn_iff.mpr hc
  have hm : c ∈ I := mem_connectedComponentIn hc
  have hs : I ⊆ S := connectedComponentIn_subset S c
  have hsub : I ⊆ Ioo a b := by
    intro y hy
    exact ⟨lt_of_not_ge fun h => ha (hs (hI.Icc_subset hy hm ⟨h,hlo.le⟩)),
      lt_of_not_ge fun h => hb (hs (hI.Icc_subset hm hy ⟨hhi.le,h⟩))⟩
  have h₁ : BddBelow I := ⟨a,fun _ hx => (hsub hx).1.le⟩
  have h₂ : BddAbove I := ⟨b,fun _ hx => (hsub hx).2.le⟩
  refine ⟨Set.Subset.antisymm ?_ (hI.Ioo_csInf_csSup_subset h₁ h₂),
    le_csInf hI.nonempty (fun _ hx => (hsub hx).1.le),
    csSup_le hI.nonempty (fun _ hx => (hsub hx).2.le)⟩
  intro x hx
  have hn : I ∈ 𝓝 x := by
    rw [show I = connectedComponentIn S x from connectedComponentIn_eq hx]
    exact connectedComponentIn_mem_nhds (ho x (hsub hx) (hs hx))
  obtain ⟨l,r,⟨hl,hr⟩,ht⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  obtain ⟨y,hy,hy'⟩ := exists_between hl
  obtain ⟨z,hz,hz'⟩ := exists_between hr
  exact ⟨(csInf_le h₁ (ht ⟨hy,hy'.trans hr⟩)).trans_lt hy',
    hz.trans_le (le_csSup h₂ (ht ⟨hl.trans hz,hz'⟩))⟩

theorem relative_component {S : Set ℝ} {d η : ℝ} (hd : d ∈ Ioo 0 1)
    (hη : d ≤ η) (hr : 0 < r)
    (hinner : ∀ a ∈ Icc (-(1-d)) (1-d), l+a*r ∈ S)
    (hleft : l+(-(1+d))*r ∉ S) (hright : l+(1+d)*r ∉ S)
    (ho : ∀ x ∈ Ioo (l+(-(1+d))*r) (l+(1+d)*r), x ∈ S → S ∈ 𝓝 x) :
    ∃ lo hi, lo < l ∧ l < hi ∧ connectedComponentIn S l = Ioo lo hi ∧
      |(l-lo)/r-1| ≤ η ∧ |(hi-l)/r-1| ≤ η := by
  let I := connectedComponentIn S l
  have h₁ : 0 < (1-d)*r := mul_pos (sub_pos.mpr hd.2) hr
  have h₂ : 0 < (1+d)*r := mul_pos (add_pos one_pos hd.1) hr
  have hm : l ∈ Icc (l-(1-d)*r) (l+(1-d)*r) := ⟨by linarith,by linarith⟩
  have hs : Icc (l-(1-d)*r) (l+(1-d)*r) ⊆ S := by
    rintro x ⟨hx,hy⟩
    have he := hinner ((x-l)/r) ⟨(le_div_iff₀ hr).mpr (by linarith),
      (div_le_iff₀ hr).mpr (by linarith)⟩
    rwa [div_mul_cancel₀ _ hr.ne',add_sub_cancel] at he
  have ht : Icc (l-(1-d)*r) (l+(1-d)*r) ⊆ I :=
    isPreconnected_Icc.subset_connectedComponentIn hm hs
  obtain ⟨he,hL,hR⟩ := open_component (hs hm) (by linarith) (by linarith) hleft hright ho
  have hh : Icc (l-(1-d)*r) (l+(1-d)*r) ⊆ Ioo (sInf I) (sSup I) := ht.trans he.subset
  have hl := (hh (left_mem_Icc.mpr (hm.1.trans hm.2))).1
  have hu := (hh (right_mem_Icc.mpr (hm.1.trans hm.2))).2
  change l+(-(1+d))*r ≤ sInf I at hL
  change sSup I ≤ l+(1+d)*r at hR
  refine ⟨sInf I,sSup I,by linarith,by linarith,he,?_,?_⟩ <;>
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hr,div_le_iff₀ hr] <;>
    constructor <;> linarith [mul_le_mul_of_nonneg_right hη hr.le]
end Crossing
