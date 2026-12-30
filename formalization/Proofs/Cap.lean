module

public import Proofs.NullCost

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Exceptional
open Adapt Cluster Crossing.Partition Propagation Moving Real
variable {n m j i : ℕ} {s M L ρ ε d a b x y t u v δ C H K : ℝ}
  {A : Path n} {P : Mesh} {T : Finset (Mat n → ℂ)}

variable {B X : Mat n} {r : ℝ} {U : Set ℝ}

theorem count_le (h : diskCap m ρ B) (hr : 0 < ρ) (z : ℂ) : (roots B).count z ≤ m := by
  have hc : ‖z-z‖ ≤ ρ := by simpa using hr.le
  rw [← Multiset.count_filter_of_pos (p := fun w => ‖w-z‖ ≤ ρ) hc]
  exact (Multiset.count_le_card _ _).trans (h z)

theorem separate (u : Fin n → ℂ) :
    ∃ r > (0:ℝ), ∀ i j, ‖u i - u j‖ ≤ 4*r → u i = u j := by
  have h : nearZero fun r => ∀ i j, ‖u i - u j‖ ≤ 4*r → u i = u j := by
    unfold nearZero
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : u i = u j
    · exact Eventually.of_forall fun _ _ => he
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    filter_upwards [eps_tends.eventually_lt_const (div_pos hp (by norm_num : (0:ℝ) < 4))] with r hr
    exact fun h => False.elim (by linarith [show r < ‖u i-u j‖/4 from hr])
  exact (near_pos.and h).exists

theorem reduce_cap {u : Fin n → ℂ} (hu : labels B u)
    (hc : ∀ z, (roots B).count z ≤ m-1)
    (hS : ∀ i j, ‖u i - u j‖ ≤ 4*r → u i = u j)
    (h : rootCost u X < r) : diskCap (m-1) r X := by
  obtain ⟨v,hv,he⟩ := rootCost_attained u X
  have hn (i : Fin n) : ‖u i-v i‖ ≤ r := (norm_le_pi_norm (u-v) i).trans (he ▸ h.le)
  intro z
  let F := Finset.univ.filter fun i => ‖v i-z‖ ≤ r
  rw [← hv,Multiset.filter_map,Multiset.card_map,← Finset.filter_val]
  change F.card ≤ _
  rcases F.eq_empty_or_nonempty with he'|⟨i,hi⟩
  · simp [he']
  have hb : ∀ j ∈ F, ‖u j-z‖ ≤ 2*r := by
    intro j hj
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (v j) _).trans
      (add_le_add (hn j) (Finset.mem_filter.mp hj).2)
  have hc' := hc (u i)
  rw [← hu,Multiset.count_map,← Finset.filter_val] at hc'
  apply le_trans (Finset.card_le_card _) (show
    (Finset.univ.filter fun j => u i = u j).card ≤ _ from hc')
  intro j hj
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,hS i j ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (by
    rw [norm_sub_rev z]
    linarith [hb i hi,hb j hj])

theorem local_cap (ha : admissible m s M L ρ a b A) (hr : 0 < ρ) (hx : x ∈ Icc a b)
    (hn : ¬ ∃ z, (roots (A x)).count z = m) :
    ∃ r > (0:ℝ), ∀ᶠ y in 𝓝[Icc a b] x, diskCap (m-1) r (A y) := by
  obtain ⟨u,hu⟩ := labels_exists (A x)
  obtain ⟨r,hp,hS⟩ := separate u
  have hc : ∀ z, (roots (A x)).count z ≤ m-1 := by
    intro z
    have he : (roots (A x)).count z ≠ m := fun h => hn ⟨_,h⟩
    have h := count_le (ha.2.2.2 x hx) hr z
    omega
  have h0 : rootCost u (A x) < r := (rootCost_self hu).trans_lt hp
  have ht := ((continuous_rootCost u).tendsto (A x)).comp (ha.2.2.1.continuous x hx)
  exact ⟨r,hp,(ht.eventually_lt_const h0).mono fun _ h => reduce_cap hu hc hS h⟩


def exceptional (A : Path n) (m : ℕ) (a b : ℝ) : Set ℝ :=
  {x ∈ Icc a b | ∃ z, (roots (A x)).count z = m}

theorem split_grid (ha : admissible m s M L ρ a b A) (hr : 0 < ρ)
    (ho : IsOpen U) (hz : exceptional A m a b ⊆ U) :
    ∃ P : Mesh, P.onInterval a b ∧ ∀ i < P.cells,
      Icc (P.cut i) (P.cut (i+1)) ⊆ U ∨
      ∃ r > (0:ℝ), ∀ y ∈ Icc (P.cut i) (P.cut (i+1)), diskCap (m-1) r (A y) := by
  let S : Set (Set ℝ) := {V | IsOpen V ∧ (V ⊆ U ∨
    ∃ r > (0:ℝ), ∀ y ∈ V ∩ Icc a b, diskCap (m-1) r (A y))}
  have h : Icc a b ⊆ ⋃₀ S := by
    intro x hx
    by_cases hu : x ∈ U
    · exact mem_sUnion.mpr ⟨U,⟨ho,Or.inl (Subset.refl _)⟩,hu⟩
    obtain ⟨r,hp,hc⟩ := local_cap ha hr hx (fun h => hu (hz ⟨hx,h⟩))
    obtain ⟨d,hd,hh⟩ := Metric.mem_nhdsWithin_iff.mp hc
    exact mem_sUnion.mpr ⟨Metric.ball x d,⟨Metric.isOpen_ball,
      Or.inr ⟨r,hp,fun _ hy => hh hy⟩⟩,Metric.mem_ball_self hd⟩
  obtain ⟨d,hd,hh⟩ := lebesgue_number_lemma_of_metric_sUnion (c := S) isCompact_Icc (fun _ hv => hv.1) h
  obtain ⟨hp,hf,-⟩ := Mesh.grid_spec ha.1 (half_pos hd)
  let P := Mesh.grid a b (d/2)
  refine ⟨P,hp,?_⟩
  intro i hi
  obtain ⟨V,hV,hb⟩ := hh _ (hp.cut_mem hi.le)
  have hs : Icc (P.cut i) (P.cut (i+1)) ⊆ V := by
    intro z hz
    apply hb
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]
    exact (sub_le_sub hz.2 le_rfl).trans_lt ((hf i hi).trans_lt (half_lt_self hd))
  rcases hV.2 with hu|⟨r,hp',hc⟩
  · exact Or.inl (hs.trans hu)
  · exact Or.inr ⟨r,hp',fun _ hy => hc _ ⟨hs hy,hp.cell_sub hi hy⟩⟩

end Exceptional
end Crossing
