module

public import Proofs.GrowthChain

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

variable (W : Bounds n m M ρ) (Q : Tests n m M ρ)
variable {U : Set ℝ}

theorem regular_piece (h : parameters n m s M L ρ) (hm : 1 < m)
    (hs : saturated m s) (ha : admissible m s M L ρ a b A)
    (hu : a ≤ u) (hv : v ≤ b) (huv : u < v)
    (hr : ∃ r > (0:ℝ), ∀ y ∈ Icc u v, diskCap (m-1) r (A y)) (hδ : 0 < δ) :
    nearZero fun ε => upper A ε u v δ (scale m s ε) := by
  obtain ⟨r,hp,hc⟩ := hr
  have hh := restrict_class ha (consequences hm hs).1 hu hv huv
  have hg : admissible (m-1) s M L r u v A := ⟨hh.1,hh.2.1,hh.2.2.1,hc⟩
  have h' : parameters n (m-1) s M L r :=
    ⟨by omega,(Nat.sub_le _ _).trans h.2.1,h.2.2.1,h.2.2.2.1,h.bounds.1,h.bounds.2.1,hp⟩
  obtain ⟨K,-,hk⟩ := growthUpper n _ s M L r h'
  unfold nearZero
  filter_upwards [hk,lower_scale hm hs K hδ] with ε hε hscale
  intro j hj t ht x hx
  exact ((hε u v A hg).2.1 _ hj _ ht _ hx).trans (add_le_add_right hscale _)

theorem indicator_pos (Q : Tests n m M ρ) (hH : 1 ≤ H) (hd : 0 < d)
    (A : Path n) (a b : ℝ) (U : Set ℝ) (z : ℝ) :
    0 ≤ U.indicator (mass Q.T H m A a b d) z :=
  Set.indicator_nonneg (fun _ _ => (zero_le_one.trans hH).trans (mass_min _ hd _ _ _ _ _ _)) _

theorem piece [NeZero n] (h : parameters n m s M L ρ) (hm : 1 < m)
    (hs : saturated m s) (ha : admissible m s M L ρ a b A)
    (hp : P.onInterval a b) (hi : i < P.cells) (hH : 1 ≤ H) (hH' : M ≤ W.radius*H)
    (hj : j ∈ Icc 1 n) (hδ : 0 < δ)
    (hcell : Icc (P.cut i) (P.cut (i+1)) ⊆ U ∨
      ∃ r > (0:ℝ), ∀ y ∈ Icc (P.cut i) (P.cut (i+1)), diskCap (m-1) r (A y)) :
    nearZero fun ε =>
      let d := scale m s ε
      let w := mass Q.T H m A a b d
      IntervalIntegrable w volume a b →
      intervalPairs (P.cut i) (P.cut (i+1)) fun x t =>
        growth A ε j x t ≤ S A j x t + allowance P (U.indicator w) (expense W Q) d δ i := by
  have hu := (hp.cut_mem hi.le).1
  have hv := (hp.cut_mem hi).2
  have huv := hp.2.2 i hi
  unfold nearZero
  rcases hcell with hbad|hgood
  · have h1 := endpoint_decay (j := j) hm hs
      (one_le_pow₀ (price_one W Q) (n := 2*n)) (transition Q) hδ
    filter_upwards [h1,scale_small hm.le h.2.2.1] with ε hb he
    dsimp only
    intro hi' t ht x hx
    have hc := subinterval W Q hm (consequences hm hs).1 ha hu hv huv hH hH' he.1
      (scale_pos _ _ he.1) (power hm hs he.1) he.2.2 hi' hj ht hx
    rw [allowance,intervalIntegral.integral_congr (f := U.indicator _)
      (g := mass Q.T H m A a b (scale m s ε))
      (fun z hz => indicator_of_mem (hbad (by rwa [uIcc_of_le huv.le] at hz)) _),← add_assoc]
    exact hc.trans (add_le_add_right hb _)
  filter_upwards [regular_piece h hm hs ha hu hv huv hgood hδ,near_pos] with ε he he'
  dsimp only
  intro _ t ht x hx
  have hl := allowance_le hp (fun z _ => indicator_pos Q hH (scale_pos m s he') A a b U z)
    (expense_pos W Q) (scale_pos m s he') (δ := δ) hi
  exact (he _ hj _ ht _ hx).trans (add_le_add_right hl _)


include W Q in
theorem per_degree [NeZero n] (h : parameters n m s M L ρ) (hm : 1 < m)
    (hs : saturated m s) (ha : admissible m s M L ρ a b A) (hab : a < b)
    (hz : volume (exceptional A m a b) = 0) (hj : j ∈ Icc 1 n) (hδ : 0 < δ) :
    nearZero fun ε => intervalPairs a b fun x t =>
      growth A ε j x t ≤ S A j x t + δ*scale m s ε := by
  let H := 1+M/W.radius
  have hr := W.radius_pos
  have hM := h.bounds.1
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have hH' : M ≤ W.radius*H := by
    unfold H
    rw [mul_add,mul_one,mul_div_cancel₀ _ hr.ne']
    exact le_add_of_nonneg_left hr.le
  have hc := expense_pos W Q
  obtain ⟨U,hU,ho,hu⟩ := mass_localize Q h hm hs ha hab hz hH
    (by positivity : 0 < δ/(2*expense W Q))
  obtain ⟨P,hp,hsplit⟩ := split_grid ha h.bounds.2.2 ho hU
  let η := δ/(2*(P.cells+1:ℝ))
  have hη : 0 < η := by unfold η; positivity
  have hstep : nearZero fun ε => ∀ i ∈ Iio P.cells,
      let d := scale m s ε
      let w := mass Q.T H m A a b d
      IntervalIntegrable w volume a b →
      intervalPairs (P.cut i) (P.cut (i+1)) fun x t =>
        growth A ε j x t ≤ S A j x t + allowance P (U.indicator w) (expense W Q) d η i :=
    (Set.finite_Iio _).eventually_all.mpr fun _ hi =>
      piece W Q h hm hs ha hp hi hH hH' hj hη (hsplit _ hi)
  unfold nearZero
  filter_upwards [hstep,hu,near_pos] with ε hε hh he
  let d := scale m s ε
  let w := mass Q.T H m A a b d
  have hd := scale_pos m s he
  have hw := fun z (_ : z ∈ Icc a b) => indicator_pos Q hH hd A a b U z
  have ht := allowance_total hp (indicator_int hh.1 ho) hc hd hδ hh.2
  have hv := growth_chain hp ha.2.2.1.continuous he hj (allowance P (U.indicator w)
      (expense W Q) d η) (fun _ hi => (mul_pos hη hd).le.trans (allowance_le hp hw hc hd hi))
      (fun _ hi => hε _ hi hh.1)
  intro t ht' x hx
  exact (hv t ht' x hx).trans (add_le_add_right ht _)

end Exceptional

theorem exceptionalMultiplicity (n m : ℕ) (s M L ρ a b : ℝ) (A : Path n)
    (h : parameters n m s M L ρ) (hm : 2 ≤ m) (hs : saturated m s)
    (hA : admissible m s M L ρ a b A)
    (hnull : volume {x ∈ Icc a b | ∃ z : ℂ, (roots (A x)).count z = m} = 0) :
    ∀ δ > (0 : ℝ), nearZero fun ε => upper A ε a b δ (ε ^ (1/(m : ℝ))) := by
  have : NeZero n := ⟨Nat.ne_zero_of_lt h.pos⟩
  intro δ hδ
  rcases hA.1.eq_or_lt with he|hab
  · subst b
    apply near_pos.mono
    intro ε he' j hj t ht x hx
    obtain rfl := le_antisymm ht.2 ht.1
    obtain rfl := le_antisymm hx.2 hx.1
    rw [growth,Volterra.U_self (int_of_Icc hA.1 hA.int) left_mem_uIcc ε,
      vol_unit hj.2,Real.log_one,mul_zero,S,intervalIntegral.integral_same,zero_add]
    exact mul_nonneg hδ.le (by positivity)
  obtain ⟨W⟩ := Adapt.bounds_exist n m M h.bounds.2.2 h.1
  obtain ⟨Q⟩ := Cluster.tests_exist n m M h.bounds.2.2 hm h.2.1
  unfold nearZero upper degrees
  apply (Set.finite_Icc _ _).eventually_all.mpr
  intro j hj
  simpa only [nearZero,Exceptional.scale_eq hm hs] using
    Exceptional.per_degree W Q h hm hs hA hab hnull hj hδ

end Crossing
