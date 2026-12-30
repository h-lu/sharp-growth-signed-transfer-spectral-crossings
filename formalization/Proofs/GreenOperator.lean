module

public import Proofs.TransportBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}

namespace Green
open Real BlockFlows
variable {B Y Z : Path n} {u v : Fin n} {R : ℝ}

def join (G : Groups n) (W : Mat n × Mat n) : Mat n :=
  Matrix.of fun i j => if G.group j < G.group i then W.1 i j
    else if G.group i < G.group j then W.2 i j else 0

theorem join_add (G : Groups n) (X Y : Mat n × Mat n) :
    join G (X+Y) = join G X + join G Y := by
  ext i j
  simp only [join,Matrix.of_apply,Matrix.add_apply,Prod.fst_add,Prod.snd_add]
  split_ifs <;> simp

theorem join_smul (G : Groups n) (s : ℝ) (X : Mat n × Mat n) :
    join G (s • X) = s • join G X := by
  ext i j
  simp only [join,Matrix.of_apply,Matrix.smul_apply,Prod.smul_fst,Prod.smul_snd]
  split_ifs <;> simp

def select (G : Groups n) : Mat n × Mat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := join G
    map_add' := join_add G
    map_smul' := join_smul G }

theorem same (G : Groups n) (X : Mat n) : select G (X,X) = G.off X := by
  change join G _ = _
  ext i j
  rcases lt_trichotomy (G.group i) (G.group j) with h|h|h
  · simp [join,Groups.off,Groups.diag,h,h.ne,not_lt_of_ge h.le]
  · simp [join,Groups.off,Groups.diag,h]
  · simp [join,Groups.off,Groups.diag,h,h.ne']

theorem select_left {D : Mat n} (hd : G.diag D = D) (X Y : Mat n) :
    select G (D*X,D*Y) = D * select G (X,Y) := by
  change join G _ = D * join G _
  ext i j
  rw [Matrix.mul_apply]
  let f := fun (k : Fin n) => if G.group j < G.group i then X k j
      else if G.group i < G.group j then Y k j else 0
  have he : join G (D*X,D*Y) i j = ∑ k, D i k * f k := by
    unfold join f
    simp only [Matrix.of_apply,Matrix.mul_apply]
    split_ifs <;> simp
  rw [he]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : G.group i = G.group k
  · simp [join,f,h]
  rw [Groups.diag_iff.mp hd i k h,zero_mul,zero_mul]

theorem select_right {D : Mat n} (hd : G.diag D = D) (X Y : Mat n) :
    select G (X*D,Y*D) = select G (X,Y) * D := by
  change join G _ = join G _ * D
  ext i j
  rw [Matrix.mul_apply]
  let f := fun (k : Fin n) => if G.group j < G.group i then X i k
      else if G.group i < G.group j then Y i k else 0
  have he : join G (X*D,Y*D) i j = ∑ k, f k * D k j := by
    unfold join f
    simp only [Matrix.of_apply,Matrix.mul_apply]
    split_ifs <;> simp
  rw [he]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : G.group k = G.group j
  · simp [join,f,h]
  rw [Groups.diag_iff.mp hd k j h,mul_zero,mul_zero]

def solve (G : Groups n) (A : Path n) (c b ε : ℝ) (B : Path n) : Path n :=
  fun x => select G (response A B ε c x,response A B ε b x)

theorem lower_initial (A B : Path n) (c b ε : ℝ) (h : G.group v < G.group u) :
    solve G A c b ε B c u v = 0 := by
  change join G _ u v = _
  simp [join,h,response]

theorem upper_terminal (A B : Path n) (c b ε : ℝ) (h : G.group u < G.group v) :
    solve G A c b ε B b u v = 0 := by
  change join G _ u v = _
  simp [join,not_lt_of_ge h.le,response]

theorem diagonal (G : Groups n) (A B : Path n) (c b ε x : ℝ) :
    G.diag (solve G A c b ε B x) = 0 := by
  ext i j
  rw [Groups.diag,Matrix.of_apply]
  split
  · next h => change join G _ i j = _; simp [join,h]
  rfl

theorem smooth (ha : ContinuousOn A (Icc c b)) (hb : ContinuousOn B (Icc c b)) (hcb : c < b)
    (G : Groups n) (ε : ℝ) : ContDiffOn ℝ 1 (solve G A c b ε B) (Icc c b) :=
  (select G).contDiff.comp_contDiffOn
    ((response_smooth ha hb hcb (left_mem_Icc.mpr hcb.le) ε).prodMk
      (response_smooth ha hb hcb (right_mem_Icc.mpr hcb.le) ε))

theorem equation (ha : ContinuousOn A (Icc c b)) (hb : ContinuousOn B (Icc c b))
    (hx : x ∈ Icc c b) (hd : G.diag (A x) = A x) (ε : ℝ) :
    let K := solve G A c b ε B
    HasDerivWithinAt K (ε⁻¹ • (A x * K x - K x * A x) + G.off (B x)) (Icc c b) x := by
  let U := response A B ε c x
  let V := response A B ε b x
  have hcb := hx.1.trans hx.2
  have hd' := (select G).hasFDerivAt.comp_hasDerivWithinAt x
    ((response_deriv ha hb (left_mem_Icc.mpr hcb) hx ε).prodMk
      (response_deriv ha hb (right_mem_Icc.mpr hcb) hx ε))
  change HasDerivWithinAt (solve G A c b ε B)
    (select G (ε⁻¹ • ((A x*U,A x*V)-(U*A x,V*A x)) + (B x,B x))) _ _ at hd'
  rw [map_add,map_smul,map_sub,select_left hd,select_right hd,same] at hd'
  exact hd'

theorem sub (ha : ContinuousOn A (Icc c b)) (hy : ContinuousOn Y (Icc c b))
    (hz : ContinuousOn Z (Icc c b)) (hx : x ∈ Icc c b) (G : Groups n) (ε : ℝ) :
    solve G A c b ε (Y-Z) x = solve G A c b ε Y x - solve G A c b ε Z x := by
  have hcb := hx.1.trans hx.2
  rw [solve,response_sub ha hy hz (left_mem_Icc.mpr hcb) hx,
    response_sub ha hy hz (right_mem_Icc.mpr hcb) hx]
  exact map_sub (select G) (_,_) (_,_)

theorem bound (hG : G.valid) (ha : ContinuousOn A (Icc c b))
    (hd : ∀ y ∈ Icc c b, G.diag (A y) = A y)
    (hb : ContinuousOn B (Icc c b)) (hB : ∀ y ∈ Icc c b, ‖B y‖ ≤ R)
    (hC : 0 < C) (hm : 0 < μ) (he : 0 < ε)
    (h : decay G A c b ε C μ) (hx : x ∈ Icc c b) :
    ‖solve G A c b ε B x‖ ≤ matrixCost n * ((C*R)*(ε/μ)) := by
  have := (norm_nonneg _).trans (hB x hx)
  refine norm_of_entries (by positivity) ?_
  intro i j
  change ‖join G _ i j‖ ≤ _
  rw [join,Matrix.of_apply]
  split
  · next h' => exact response_lower hG ha hd hb hB hC hm he h hx h'
  split
  · next h' => exact response_upper hG ha hd hb hB hC hm he h hx h'
  rw [norm_zero];positivity

end Green
end Crossing
