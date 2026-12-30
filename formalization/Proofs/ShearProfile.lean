module

public import Proofs.Experiment

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Shear
open Examples Real
variable {u r ε x a b c : ℝ} {A : Path 2}

def triMap : (ℝ × ℝ × ℝ) →L[ℝ] Mat 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => tri p.1 p.2.1 p.2.2
    map_add' := fun _ _ => tri_add.symm
    map_smul' := fun _ _ => tri_smul.symm }

theorem tri_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {f g h : E → ℝ} (hf : ContDiff ℝ k f)
    (hg : ContDiff ℝ k g) (hh : ContDiff ℝ k h) :
    ContDiff ℝ k (fun y => tri (f y) (g y) (h y)) :=
  triMap.contDiff.comp (hf.prodMk (hg.prodMk hh))

theorem tri_deriv {f g h : ℝ → ℝ}
    (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) (hh : HasDerivAt h c x) :
    HasDerivAt (fun y => tri (f y) (g y) (h y)) (tri a b c) x :=
  triMap.hasFDerivAt.comp_hasDerivAt x (hf.prodMk (hg.prodMk hh))

/-- Insert the shear while both exponents coincide. Turn on the gap later. -/
def insert (x : ℝ) := smoothTransition (4*(x+1))
def turn (x : ℝ) := smoothTransition (4*x+2)
def ramp (x : ℝ) := x * turn x
def base (u x : ℝ) := -u*(x+1) + (1+u)*ramp x
def split (r x : ℝ) := ramp x - r*turn x

def base' (u x : ℝ) := -u + (1+u)*deriv ramp x
def split' (r x : ℝ) := deriv ramp x - r*deriv turn x

def field (u r ε x : ℝ) : Mat 2 :=
  tri (base' u x + split' r x) (base' u x) (ε * deriv insert x)

def curve (u r ε x : ℝ) : Mat 2 :=
  tri (exp ((base u x + split r x)/ε)) (exp (base u x/ε))
    (exp (base u x/ε) * insert x)

theorem insert_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) insert :=
  smoothTransition.contDiff.comp (f := fun x : ℝ => 4*(x+1)) (by fun_prop)

theorem turn_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) turn :=
  smoothTransition.contDiff.comp (f := fun x : ℝ => 4*x+2) (by fun_prop)

theorem ramp_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) ramp := contDiff_id.mul turn_smooth

theorem base_deriv (u x : ℝ) : HasDerivAt (base u) (base' u x) x := by
  have h := (contDiff_infty_iff_deriv.mp ramp_smooth).1 x
  simpa only [mul_one] using!
    ((((hasDerivAt_id' x).add_const 1).const_mul (-u)).add (h.hasDerivAt.const_mul (1+u)))

theorem split_deriv (r x : ℝ) : HasDerivAt (split r) (split' r x) x :=
  ((contDiff_infty_iff_deriv.mp ramp_smooth).1 x).hasDerivAt.sub
    (((contDiff_infty_iff_deriv.mp turn_smooth).1 x).hasDerivAt.const_mul r)

theorem field_smooth (k : ℕ) :
    ContDiff ℝ k (fun p : (ℝ × ℝ × ℝ) × ℝ => field p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have h1 : ContDiff ℝ k (deriv ramp) := (contDiff_infty_iff_deriv.mp ramp_smooth).2.of_le
    (by exact_mod_cast le_top)
  have h2 : ContDiff ℝ k (deriv turn) := (contDiff_infty_iff_deriv.mp turn_smooth).2.of_le
    (by exact_mod_cast le_top)
  have h3 : ContDiff ℝ k (deriv insert) := (contDiff_infty_iff_deriv.mp insert_smooth).2.of_le
    (by exact_mod_cast le_top)
  unfold field base' split'
  apply tri_smooth <;> fun_prop


theorem field_regular (l m : ℝ) :
    ∃ C > (0:ℝ), ∀ u ∈ Icc l m, ∀ r ∈ Icc l m, ∀ ε ∈ Icc (0:ℝ) 1,
      cs 0 1 C (-1) 1 (field u r ε) := by
  let D := (Icc l m ×ˢ Icc l m ×ˢ Icc (0:ℝ) 1) ×ˢ Icc (-1:ℝ) 1
  have hcompact : IsCompact D := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
    isCompact_Icc
  have hconvex : Convex ℝ D :=
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))).prod (convex_Icc _ _)
  have hc : ContDiff ℝ 1 (fun p : (ℝ × ℝ × ℝ) × ℝ => field p.1.1 p.1.2.1 p.1.2.2 p.2) :=
    field_smooth 1
  obtain ⟨K,hK⟩ := hc.contDiffOn.exists_lipschitzOnWith one_ne_zero hconvex hcompact
  obtain ⟨B,hB⟩ := hcompact.exists_bound_of_continuousOn hc.continuous.continuousOn
  refine ⟨max 1 (max B K),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro u hu r hr ε he
  have hp : (u,r,ε) ∈ Icc l m ×ˢ Icc l m ×ˢ Icc (0:ℝ) 1 := ⟨hu,hr,he⟩
  refine ⟨((field_smooth 0).comp (contDiff_const (c := (u,r,ε)) |>.prodMk contDiff_id)).contDiffOn,
    ?_,?_⟩
  · intro k hk x hx
    rw [Nat.eq_zero_of_le_zero hk,iteratedDerivWithin_zero]
    exact (hB ((u,r,ε),x) ⟨hp,hx⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro x hx y hy
    have h := hK.dist_le_mul ((u,r,ε),x) ⟨hp,hx⟩ ((u,r,ε),y) ⟨hp,hy⟩
    rw [dist_eq_norm,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq] at h
    rw [iteratedDerivWithin_zero,Real.rpow_one]
    exact h.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _))

theorem insert_zero : insert (-1) = 0 := smoothTransition.zero_of_nonpos (by norm_num)
theorem turn_zero : turn (-1) = 0 := smoothTransition.zero_of_nonpos (by norm_num)

theorem insert_end (hx : -(3/4) ≤ x) : insert x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem turn_end (hx : -(1/4) ≤ x) : turn x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem insert_deriv_end (hx : -(3/4) < x) : deriv insert x = 0 := by
  have he : insert =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact insert_end (le_of_lt hy)
  rw [he.deriv_eq]
  simp

theorem field_post (hx : 0 ≤ x) : field u r ε x = !![2,0;0,1] := by
  have ht : turn =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [lt_mem_nhds (show -(1/4) < x by linarith)] with y hy
    exact turn_end (le_of_lt hy)
  have hr : ramp =ᶠ[𝓝 x] id := by
    filter_upwards [ht] with y hy
    simp [ramp,hy]
  rw [field, base',split',ht.deriv_eq,hr.deriv_eq,insert_deriv_end (by linarith)]
  norm_num [tri]

theorem curve_initial (u r ε : ℝ) : curve u r ε (-1) = 1 := by
  simp [curve,base,split,ramp,insert_zero,turn_zero]

theorem curve_post (hx : 0 ≤ x) : curve u r ε x = shear u r ε x true := by
  have hf : base u x = x-u := by rw [base,ramp,turn_end (by linarith)]; ring
  have hg : base u x + split r x = 2*x-u-r := by
    rw [hf,split,ramp,turn_end (by linarith)]
    ring
  rw [curve, hg, hf,insert_end (by linarith),mul_one,true_eq]
  rfl


theorem curve_smooth (u r ε : ℝ) : ContDiff ℝ 1 (curve u r ε) := by
  have h1 : ContDiff ℝ 1 insert := insert_smooth.of_le (by exact_mod_cast le_top)
  have h2 : ContDiff ℝ 1 turn := turn_smooth.of_le (by exact_mod_cast le_top)
  have h3 : ContDiff ℝ 1 ramp := ramp_smooth.of_le (by exact_mod_cast le_top)
  unfold curve base split
  apply tri_smooth <;> fun_prop

theorem curve_deriv (he : 0 < ε) (u r x : ℝ) :
    HasDerivAt (curve u r ε) (ε⁻¹ • (field u r ε x * curve u r ε x)) x := by
  have h1 := (((base_deriv u x).add (split_deriv r x)).div_const ε).exp
  have h2 := ((base_deriv u x).div_const ε).exp
  have h3 := ((contDiff_infty_iff_deriv.mp insert_smooth).1 x).hasDerivAt
  have hd := tri_deriv h1 h2 (h2.mul h3)
  convert hd using 1
  · rfl
  rw [field,curve,tri_mul,tri_smul, Pi.add_apply]
  congr 1
  · ring
  · ring
  · rcases lt_or_ge (-(3/4)) x with hx | hx
    · rw [insert_deriv_end hx]
      ring
    · have ht : turn x = 0 := smoothTransition.zero_of_nonpos (by linarith)
      have hs : split r x = 0 := by simp [split,ramp,ht]
      rw [hs,add_zero]
      field_simp
      ring

theorem field_each (u r ε : ℝ) (k : ℕ) : ContDiff ℝ k (field u r ε) :=
  (field_smooth k).comp (contDiff_const (c := (u,r,ε)) |>.prodMk contDiff_id)

theorem curve_eq (he : 0 < ε) (u r : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    U (field u r ε) ε x (-1) = curve u r ε x := by
  have habit : (-1:ℝ) ≤ 1 := by norm_num
  have hf := fundamentalMatrix 2 (-1) 1 ε (field u r ε) habit he
    (field_each u r ε 0).continuous.continuousOn.integrableOn_Icc
  have hs : solves (field u r ε) ε (-1) 1 (-1) (curve u r ε) :=
    ⟨curve_initial _ _ _,(curve_smooth u r ε).contDiffOn.absolutelyContinuousOnInterval,
      Eventually.of_forall (curve_deriv he u r)⟩
  exact ((hf _ (left_mem_Icc.mpr habit)).2.1 _ hs hx).symm


theorem insert_bound : ∃ k > (0:ℝ), ∀ x ∈ Icc (-1:ℝ) 0, insert x ≤ k*(x+1) := by
  have hs : ContDiff ℝ 1 insert := insert_smooth.of_le (by exact_mod_cast le_top)
  obtain ⟨K,hK⟩ := hs.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-1:ℝ) 0) isCompact_Icc
  refine ⟨K+1, by positivity, ?_⟩
  intro x hx
  have h := hK.dist_le_mul x hx (-1) (left_mem_Icc.mpr (by norm_num))
  have h0 : 0 ≤ x+1 := by linarith [hx.1]
  rw [insert_zero,Real.dist_eq,sub_zero,Real.dist_eq,sub_neg_eq_add,abs_of_nonneg h0] at h
  linarith [le_abs_self (insert x)]

theorem curve_contracts (he : 0 < ε) (hu : 0 < u) (hr : 0 < r)
    (hx : x ∈ Ioc (-1:ℝ) 0) (hs : ε * insert x < u * (x+1)) :
    ‖curve u r ε x‖ < 1 := by
  have ht : 0 ≤ turn x := smoothTransition.nonneg _
  have hi : 0 ≤ insert x := smoothTransition.nonneg _
  have hw : ramp x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx.2 ht
  have hg : split r x ≤ 0 := sub_nonpos.mpr (hw.trans (mul_nonneg hr.le ht))
  have hf : base u x ≤ -u * (x+1) := add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hw)
  have ht' : base u x / ε + insert x < 0 := by
    rw [← lt_neg_iff_add_neg, div_lt_iff₀ he]
    linarith
  apply (tri_bound _ _ _).trans_lt
  rw [abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),abs_of_nonneg (by positivity),
    max_eq_right (exp_le_exp.mpr (div_le_div_of_nonneg_right (add_le_of_nonpos_right hg) he.le))]
  calc
    _ = exp (base u x/ε) * (insert x + 1) := by ring
    _ ≤ exp (base u x/ε) * exp (insert x) :=
      mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
    _ < 1 := by rw [← exp_add,exp_lt_one_iff]; exact ht'

theorem shear_uniform {l m : ℝ} (hl : 0 < l) :
    ∃ C > (0:ℝ), nearZero fun ε => ∀ u ∈ Icc l m, ∀ r ∈ Icc l m,
      ∃ A, shearPath A u r ε ∧ cs 0 1 C (-1) 1 A := by
  obtain ⟨C,hC,hreg⟩ := field_regular l m
  obtain ⟨k,hk,hk'⟩ := insert_bound
  refine ⟨C,hC,?_⟩
  unfold nearZero
  filter_upwards [near_pos, eps_tends.eventually (gt_mem_nhds (div_pos hl hk)),
    eps_tends.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with ε he hkε h1
  intro u hu r hr
  refine ⟨field u r ε, ?_,hreg _ hu _ hr _ ⟨he.le,le_of_lt h1⟩⟩
  refine ⟨⟨fun k => (field_each u r ε k).contDiffOn, fun _ _ => tri_real _ _ _,?_⟩,?_⟩
  · intro v hv
    refine ⟨by norm_num,zero_le_one,hv,?_⟩
    intro x hx
    rw [radius, curve_eq he u r ⟨hx.1.le,hx.2.trans zero_le_one⟩]
    apply (norm_act_le _ _).trans_lt
    rw [hv,mul_one]
    apply curve_contracts he (hl.trans_le hu.1) (hl.trans_le hr.1) hx
    apply (mul_le_mul_of_nonneg_left (hk' _ ⟨hx.1.le,hx.2⟩) he.le).trans_lt
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (((lt_div_iff₀ hk).mp hkε).trans_le hu.1)
      (by linarith [hx.1])
  · intro x hx
    refine ⟨field_post hx.1, ?_⟩
    rw [curve_eq he u r ⟨(neg_nonpos.mpr zero_le_one).trans hx.1,hx.2⟩,curve_post hx.1]

end Shear

open Examples Shear

theorem shearRealization (l u₁ : ℝ) (hl : 0 < l) (hu : l ≤ u₁) :
    ∃ C > (0 : ℝ), nearZero fun ε =>
      ∀ u ∈ Icc l u₁, ∀ r ∈ Icc l u₁,
        (∃ A, shearPath A u r ε ∧ cs 0 1 C (-1) 1 A) ∧
        ∀ A, shearPath A u r ε → ∀ x ∈ Icc (0 : ℝ) 1,
          let T := experiment A ε
          T.Y x = shear u r ε x false ∧ T.gaps 0 x = x ∧ T.χ 0 x = Real.exp (-x/ε) := by
  obtain ⟨C,hC,hs⟩ := shear_uniform (m := u₁) hl
  refine ⟨C,hC,?_⟩
  unfold nearZero
  filter_upwards [hs] with ε he
  intro u hu' r hr
  exact ⟨he u hu' r hr, fun A h x hx =>
    ⟨experiment_Y h hx,experiment_gap h hx,experiment_chi h hx⟩⟩

end Crossing
