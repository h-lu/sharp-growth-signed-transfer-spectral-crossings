module

public import Proofs.Switch

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Moving
open Real Adapt Cluster Propagation
variable {n m j i : ℕ} {M L ρ s ε d R η K C a b x t : ℝ}
  {A E Y : Path n} {P : Mesh} {ζ : ℂ} {B X V U D : Mat n}
variable (W : Bounds n m M ρ) (T : Tests n m M ρ)

def path (F : Frame B η) (A : Path n) (ζ : ℂ) : Path n :=
  fun x => F.S (B + ζ • (A x-B))

theorem lip_frame (hB : Good m M ρ B) (hη : η ∈ Ioc (0:ℝ) 1) (F : Frame B η)
    (hv : W.Close B V η) (hu : W.Close B U η) :
    ‖F.S V - F.S U‖ ≤ matrixCost n * (W.L/η^(m-1) * ‖V-U‖) := by
  have := W.pos
  have := hη.1
  rw [Frame.S,Frame.S,Nodes.coords,Nodes.coords,stack_sub]
  exact stack_bound F.p (by positivity) (fun i =>
    W.slots _ hB.1 hB.2 _ hη F.D i _ _ (W.close_norm hB hη hv) (W.close_norm hB hη hu))

theorem lip_path (hB : Good m M ρ B) (hm : 1 < m)
    (hd : 0 < d) (hR : R ∈ Icc 2 (1/d)) (hζ : ‖ζ‖ ≤ R) (F : Frame B (R*d))
    (hA : regular s M a b A) (hs : 1 < s) (hsub : Icc t x ⊆ Icc a b)
    (hv : ∀ z ∈ Icc t x, W.Close B (B + ζ • (A z-B)) (R*d)) :
    LipschitzOnWith ⟨velocity W/d^(m-1),
      div_nonneg (velocity_nonneg W ((norm_nonneg _).trans hB.1)) (by positivity)⟩
      (path F A ζ) (Icc t x) := by
  obtain ⟨hη,_,hr⟩ := Fixed.scale_facts hd hR
  have h0 := hη.1
  have hM := (norm_nonneg _).trans hB.1
  have hL := W.pos
  have h' := scaled_power hm hd hr hζ
  have h'' : W.L/(R*d)^(m-1)*‖ζ‖ ≤ W.L/d^(m-1) := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left h' hL.le
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro y hy z hz
  rw [dist_eq_norm,Real.dist_eq]
  apply (lip_frame W hB hη F (hv _ hy) (hv _ hz)).trans
  rw [add_sub_add_left_eq_sub,← smul_sub,sub_sub_sub_cancel_right,norm_smul,← mul_assoc (W.L / _)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul h'' (Partition.lip hA hs (hsub hy) (hsub hz))
    (norm_nonneg _) (by positivity)) (matrixCost_pos _).le).trans_eq
  change _ = velocity W / d^(m-1) * |y-z|
  rw [velocity]
  ring

theorem cell [NeZero n] (hm : 1 < m) (hs : 1 < s) (ha : admissible m s M L ρ a b A)
    (hp : P.onInterval a b) (hf : Partition.Fits W T A P d)
    (he : 0 < ε) (hd : 0 < d) (hed : ε ≤ d^m)
    (hR : R ∈ Icc 2 (1/d)) (hζ : ‖ζ‖ ≤ R)
    (hK : spectral n (max 1 T.C) + motion W ≤ K) (hK' : perturb W ≤ K)
    (hE : IntervalIntegrable E volume a b) (hj : j ∈ Icc 1 n)
    (hY : Evolves (drive P A E ζ) ε a b Y) (F : ∀ u, Frame (A u) (R*d))
    (hi : i < P.cells) (ht : t ∈ Icc (P.cut i) (P.cut (i+1))) (hx : x ∈ Icc t (P.cut (i+1))) :
    vol j ((F x).S (A x) * Y x) ≤
      exp ((∫ w in t..x, rate A E m j ε d (R*d) K w) + jump n (max 1 T.C)) *
        vol j ((F t).S (A t) * Y t) := by
  let B := A (P.cut i)
  let G := F (P.cut i)
  have hB := ha.good _ (hp.cut_mem hi.le)
  obtain ⟨hη,hle,_⟩ := Fixed.scale_facts hd hR
  obtain ⟨ht',hx'⟩ := inside_cell hp hi ht hx
  have hx'' : x ∈ Icc a b := ⟨ht'.1.trans hx.1,hx'.2⟩
  have hsub := Icc_subset_Icc ht.1 hx.2
  have hv := hsub (right_mem_Icc.mpr hx.1)
  have hg := fun u hu => ha.good u (hp.cell_sub hi hu)
  have hself := fun u hu => compare_self W T hm hB (hg u hu).1 hd hR
    (hf.size i hi u hu) (hf.test i hi u hu)
  have hscaled := fun u hu => compare_scaled W T hm hB (hg u hu).1 hd hR hζ
    (hf.size i hi u hu) (hf.test i hi u hu)
  have hC : 1 ≤ max 1 T.C := le_max_left _ _
  have hc := zero_lt_one.trans_le hC
  have hsw := fun u hu => switch W hB (hg u hu) hη (hself u hu).1 (hself u hu).2
    (hscaled u hu).1 hC G (F u)
  apply volume_switch hj.2 (change_nonneg n hc) (change_nonneg n hc)
    (W.inverse_bound hB hη G (hscaled x hv).1).1 (F t).det_ne
    (hsw x hv).1 (hsw t ht).2
  have hLip := lip_path W hB hm hd hR hζ G ha.2.2.1 hs (Icc_subset_Icc ht'.1 hx'.2)
    (fun z hz => (hscaled z (hsub hz)).1)
  have hac : AbsolutelyContinuousOnInterval (path G A ζ) t x :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hx.1])
  have hint := interval_sub (rate_int ha.2.2.1.continuous hp.le hE m j ε d (R*d) K) ht' hx''
  apply transformed_energy hx.1 (hY.restrictIcc ht' hx') hac hint
  filter_upwards [(ac_velocity hx.1 hac).2, ae_interior] with u hu hu'
  have hu'' : u ∈ Ico (P.cut i) (P.cut (i+1)) := ⟨ht.1.trans hu'.1.le,hu'.2.trans_le hx.2⟩
  have hu0 := Ico_subset_Icc_self hu''
  obtain ⟨hcv,hpv⟩ := hscaled u hu0
  obtain ⟨hcx,hpx⟩ := hself u hu0
  refine ⟨_,hu,(W.inverse_bound hB hη G hcv).1,?_⟩
  rw [drive_on hp hi A E ζ hu'']
  exact dissipates W hB hη hcx hpx hcv hpv hc hd hle G he hed
    (hu.le_of_lipschitzOn (Icc_mem_nhds hu'.1 hu'.2) hLip) hj.2 hK hK' _


end Moving
end Crossing
