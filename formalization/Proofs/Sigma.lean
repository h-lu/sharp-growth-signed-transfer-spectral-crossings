module

public import Proofs.Resolvent
public import Proofs.Singular
public import Proofs.One

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n j : ℕ} {B Y Z : Mat n} {u v : Fin n → ℂ} {h r : ℝ}

theorem paired.symm (hp : paired B Y h) : paired Y B h := by
  obtain ⟨u,v,hu,hv,hw⟩ := hp
  exact ⟨v,u,hv,hu,fun i => by rw [norm_sub_rev]; exact hw i⟩

theorem paired.align (hp : paired B Y h) (hu : labels B u) :
    ∃ v, labels Y v ∧ ∀ i, ‖u i - v i‖ ≤ h := by
  obtain ⟨u',v,hu',hv,hw⟩ := hp
  obtain ⟨e,he⟩ := perm_of_same_values (Eq.trans hu hu'.symm)
  exact ⟨v ∘ e,labels.perm hv e,fun i => by rw [he]; exact hw (e i)⟩

theorem paired.trans (hp : paired B Y h) (hq : paired Y Z r) : paired B Z (h+r) := by
  obtain ⟨u,v,hu,hv,hw⟩ := hp
  obtain ⟨w,hw',hc⟩ := hq.align hv
  exact ⟨u,w,hu,hw',fun i => (norm_sub_le_norm_sub_add_norm_sub _ (v i) _).trans
    (add_le_add (hw i) (hc i))⟩

theorem paired.refl (B : Mat n) : paired B B 0 := by
  obtain ⟨u,hu⟩ := labels_exists B
  exact ⟨u,u,hu,hu,by simp⟩

theorem sigma_sum (hj : j ≤ n) (B : Mat n) :
    sigma j B = ∑ k : Fin j, alpha B k := by
  rw [sigma_eq_prefix]
  refine Finset.sum_bij (fun (i : Fin n) h => (⟨i.val, (Finset.mem_filter.mp h).2⟩ : Fin j))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb he
    exact Fin.ext (congrArg (Fin.val (n := j)) he)
  · intro i _
    exact ⟨Fin.castLE hj i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩,rfl⟩

theorem labels.sigma_eq (hu : labels B u) (ho : Antitone fun i => (u i).re) (hj : j ≤ n) :
    sigma j B = ∑ k : Fin j, (u (Fin.castLE hj k)).re := by
  rw [sigma_sum hj]
  exact Finset.sum_congr rfl (fun k _ => hu.alpha_eq ho (Fin.castLE hj k))

theorem labels.sum_le (hu : labels B u) (ι : Fin j → Fin n) (hi : Function.Injective ι) :
    ∑ i, (u (ι i)).re ≤ sigma j B := by
  obtain ⟨v,hv,hord⟩ := ordered_labels B
  obtain ⟨e,he⟩ := perm_of_same_values (Eq.trans hu (Eq.symm hv))
  let J := Finset.univ.image (e ∘ ι)
  have hι := e.injective.comp hi
  have hJ : J.card = j := by simp [J, Finset.card_image_of_injective _ hι]
  let I := J.orderEmbOfFin hJ
  have hj : j ≤ n := by simpa using Fintype.card_le_of_injective ι hi
  rw [hv.sigma_eq hord hj,he]
  calc
    _ = ∑ i ∈ J, (v i).re := (Finset.sum_image hι.injOn).symm
    _ = ∑ i, (v (I i)).re := by
      conv_lhs => rw [← J.image_orderEmbOfFin_univ hJ]
      exact Finset.sum_image I.injective.injOn
    _ ≤ _ := Finset.sum_le_sum fun i _ => hord (index_val_le I i)

theorem paired.sigma_le (hp : paired B Y h) (hj : j ≤ n) :
    sigma j B ≤ sigma j Y + j*h := by
  obtain ⟨u,hu,ho⟩ := ordered_labels B
  obtain ⟨v,hv,hc⟩ := hp.align hu
  rw [hu.sigma_eq ho hj]
  calc
    _ ≤ ∑ i : Fin j, ((v (Fin.castLE hj i)).re + h) := by
      refine Finset.sum_le_sum fun i _ => sub_le_iff_le_add'.mp ?_
      rw [← Complex.sub_re]
      exact le_trans (Complex.re_le_norm _) (hc (Fin.castLE hj i))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact add_le_add_left (hv.sum_le _ (Fin.castLEOrderEmb hj).injective) _

theorem labels_diagonal (u : Fin n → ℂ) : labels (Matrix.diagonal u) u :=
  (roots_diagonal u).symm

theorem alpha_abs (B : Mat n) (i : Fin n) : |alpha B i| ≤ ‖B‖ := by
  obtain ⟨v,hv,ho⟩ := ordered_labels B
  rw [hv.alpha_eq ho]
  exact (Complex.abs_re_le_norm _).trans (norm_root_le (hv.mem i))

theorem sigma_abs (B : Mat n) (hj : j ≤ n) : |sigma j B| ≤ j*‖B‖ := by
  rw [sigma_sum hj]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum (fun i _ => alpha_abs B (Fin.castLE hj i))).trans_eq (by simp)

theorem vol_le_pow (A : Mat n) (hj : j ≤ n) : vol j A ≤ ‖A‖^j := by
  rw [vol_product A hj]
  rcases j.eq_zero_or_pos with hz|hp
  · simp [hz]
  have h₁ : sv A 0 = ‖A‖ := by
    simpa using (vol_product A (show 1 ≤ n from hp.trans_le hj)).symm
  calc
    _ ≤ ∏ _ ∈ Finset.range j, ‖A‖ := Finset.prod_le_prod₀ (fun i _ => sv_nonneg _ _)
      (fun i _ => ((Matrix.toEuclideanLin A).singularValues_antitone (Nat.zero_le i)).trans_eq h₁)
    _ = _ := by simp

end Crossing
