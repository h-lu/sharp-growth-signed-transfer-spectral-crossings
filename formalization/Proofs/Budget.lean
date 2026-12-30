module

public import Proofs.Density

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Partition
open Cluster Adapt Variation Real
variable {n m i : ℕ} {s M L ρ d a b x y t ε δ C : ℝ} {A : Path n}
  {P : Mesh} {f c : Mat n → ℂ}

theorem rates (hm : 1 < m) (hs : 0 < s) (he : 0 < ε) (he' : ε ≤ 1) :
    let d := scale m s ε
    1 / d^(m-1) + d^(-(m:ℝ)/s) ≤ 2*d/ε := by
  let d := scale m s ε
  have hd : 0 < d := scale_pos _ _ he
  have h1 : 1 / d^(m-1) ≤ d / ε := by
    rw [div_le_div_iff₀ (by positivity) he,one_mul,← pow_succ',Nat.sub_add_cancel hm.le]
    exact eps_le_scale_pow hm he he' s
  have h2 : d^(-(m:ℝ)/s) ≤ d / ε := by
    rw [neg_div,rpow_neg hd.le,← inv_div ε d,inv_le_inv₀ (by positivity) (by positivity)]
    have h := rpow_le_rpow (by positivity : 0 ≤ (ε/d)^s)
      (scale_balance hm hs he he') (by positivity : (0:ℝ) ≤ 1/s)
    rwa [← rpow_mul (by positivity : 0 ≤ ε/d),mul_one_div_cancel hs.ne',rpow_one,
      ← rpow_natCast_mul hd.le,mul_one_div] at h
  dsimp only
  rw [two_mul,add_div]
  exact add_le_add h1 h2

theorem cost_bound (hm : 1 < m) (hs : 0 < s) (he : 0 < ε) (he' : ε ≤ 1) :
    let d := scale m s ε
    factor m s d / d^(m-1) ≤ 2*d/ε := by
  let d := scale m s ε
  have hd : 0 < d := scale_pos _ _ he
  have heq : factor m s d / d^(m-1) = 1 / d^(m-1) + d^(-(m:ℝ)/s) := by
    rw [factor,add_div,← rpow_natCast d (m-1),Nat.cast_sub hm.le,Nat.cast_one,
      ← rpow_sub hd,show (m:ℝ)-1-m/s-(m-1) = -m/s by ring]
  exact heq.trans_le (rates hm hs he he')

structure Fits (W : Bounds n m M ρ) (T : Tests n m M ρ) (A : Path n) (P : Mesh) (d : ℝ) : Prop where
  fine : P.fine (d^(m-1))
  size : Propagation.size P A (W.radius*d^(m-1))
  test : ∀ i < P.cells, ∀ x ∈ Icc (P.cut i) (P.cut (i+1)), Small T.T m d (A (P.cut i)) (A x)

theorem build (W : Bounds n m M ρ) (T : Tests n m M ρ) (hm : 1 < m)
    (hs : s ∈ Ioc 1 2) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ D > (0:ℝ), ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ (a b : ℝ) (A : Path n),
      admissible m s M L ρ a b A → ∃ P : Mesh, P.onInterval a b ∧
      Fits W T A P (scale m s ε) ∧ (P.cells:ℝ) ≤ D*scale m s ε/ε := by
  let H := 1 + M/W.radius
  have hr := W.radius_pos
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have hH' : M ≤ W.radius * H := by
    rw [show H = 1 + M/W.radius from rfl,mul_add,mul_one,mul_div_cancel₀ _ hr.ne']
    exact le_add_of_nonneg_left hr.le
  obtain ⟨C,hC,h⟩ := total_bound T.smooth hH hm hs hM hL
  refine ⟨2*C+1,by positivity,?_⟩
  intro ε he he' a b A ha
  let d := scale m s ε
  have hd : 0 < d := scale_pos _ _ he
  rcases ha.1.eq_or_lt with heq|hab
  · subst b
    let P : Mesh := ⟨0,fun _ => a⟩
    refine ⟨P,⟨rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩,
      ⟨fun i hi => (Nat.not_lt_zero i hi).elim,fun i hi => (Nat.not_lt_zero i hi).elim,
        fun i hi => (Nat.not_lt_zero i hi).elim⟩,?_⟩
    change ((0:ℕ):ℝ) ≤ (2*C+1)*d/ε
    rw [Nat.cast_zero]; positivity
  obtain ⟨hi,hb⟩ := h A a b d ha.2.2.1 hab ha.2.1 hd
  have hw : ∀ z ∈ Icc a b, 1 ≤ mass T.T H m A a b d z :=
    fun _ _ => hH.trans (mass_min H hd T.T A m a b _)
  obtain ⟨P,hp,hl,hc⟩ := Mesh.by_integral hab.le
    (by positivity : 0 < d^(m-1)) hi hw
  refine ⟨P,hp,⟨hl.fine hp hi hw,local_size hr hH' hd hs.1 ha.2.2.1 hi hp hl,
    local_test T.smooth hH hm hab hd hs.1 ha.2.2.1 hi hp hl⟩,hc.trans ?_⟩
  have hs' := zero_lt_one.trans hs.1
  have hc' := (div_le_div_of_nonneg_right hb (by positivity : 0 ≤ d^(m-1)))
  rw [mul_div_assoc] at hc'
  refine (add_le_add (hc'.trans (mul_le_mul_of_nonneg_left (cost_bound hm hs' he he') hC.le))
    ((one_le_div he).mpr (eps_le_scale hm.le hs' he he'))).trans_eq ?_
  ring

end Partition
end Crossing
