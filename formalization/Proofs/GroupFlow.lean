module

public import Proofs.TerminalData
public import Proofs.ClassicalFlow

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}

variable {Y : Path n}

theorem iw (hx : x ∈ Icc a b) : x ∈ uIcc a b := by rwa [uIcc_of_le (hx.1.trans hx.2)]

theorem cont_int (hc : ContinuousOn A (Icc a b)) (hab : a ≤ b) :
    IntervalIntegrable A volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hc.integrableOn_Icc

theorem unperturbed_eq (hc : ContinuousOn A (Icc a b))
    (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) (ε : ℝ) : (U A ε x t)⁻¹ = U A ε t x :=
  Matrix.inv_eq_right_inv (U_mul_reverse (ht.1.trans ht.2)
    (cont_int hc (ht.1.trans ht.2)) (iw ht) (iw hx) ε)

theorem det_flow (hc : ContinuousOn A (Icc a b))
    (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) (ε : ℝ) : (U A ε x t).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (U_mul_reverse (ht.1.trans ht.2)
    (cont_int hc (ht.1.trans ht.2)) (iw ht) (iw hx) ε)

theorem product_flow (hc : ContinuousOn A (Icc a b))
    (ht : t ∈ Icc a b) (hp : p ∈ Icc a b) (hx : x ∈ Icc a b) (ε : ℝ) :
    U A ε x p * U A ε p t = U A ε x t :=
  U_compose (ht.1.trans ht.2) (cont_int hc (ht.1.trans ht.2)) (iw ht) (iw hp) (iw hx) ε

theorem Evolves.eval (hy : Evolves A ε a b Y) (hc : ContinuousOn A (Icc a b))
    (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) : Y x = U A ε x t * Y t := by
  have hab := ht.1.trans ht.2
  have hI := cont_int hc hab
  exact hy.unique ((evolves_U hab hI (iw ht) ε).mul_const (Y t)) hab hI (iw ht)
    (by simp [U_aa]) (iw hx)

theorem evolves_classical (hs : ContDiffOn ℝ 1 Y (Icc a b)) (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt Y (ε⁻¹ • (A x * Y x)) (Icc a b) x) :
    Evolves A ε a b Y := by
  constructor
  · exact ContDiffOn.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hab])
  filter_upwards [ae_interior] with y hy
  exact (hd _ (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)

theorem flow_map {B : Path m} (L : Mat n →L[ℝ] Mat m) (hL : L 1 = 1)
    (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hc : ∀ y ∈ Icc a b, ∀ Z, L (A y * Z) = B y * L Z)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) (ε : ℝ) :
    L (U A ε x t) = U B ε x t := by
  have hab := ht.1.trans ht.2
  have hu := evolves_U hab (cont_int hA hab) (iw ht) ε
  have he : Evolves B ε a b (fun y => L (U A ε y t)) := by
    refine ⟨L.lipschitzWith.comp_absolutelyContinuousOnInterval hu.1,?_⟩
    filter_upwards [hu.2,ae_restrict_mem measurableSet_Icc] with y hy h
    simpa only [map_smul,hc y h] using! L.hasFDerivAt.comp_hasDerivAt y hy
  simpa only [U_aa,hL,mul_one] using he.eval hB ht hx

theorem Groups.diag_left (h : G.diag (A x) = A x) (Z : Mat n) :
    G.diag (A x * Z) = A x * G.diag Z := by
  ext i j
  simp only [diag,Matrix.of_apply,Matrix.mul_apply]
  split
  · rename_i he
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : G.group i = G.group k
    · rw [ite_eq_left (hk.symm.trans he)]
    rw [diag_iff.mp h i k hk,zero_mul,zero_mul]
  · rename_i he
    symm
    apply Finset.sum_eq_zero
    intro k _
    split
    · next hk => rw [diag_iff.mp h i k (fun e => he (e.trans hk)),zero_mul]
    rw [mul_zero]

theorem Groups.diag_U (hA : ContinuousOn A (Icc a b))
    (hd : ∀ x ∈ Icc a b, G.diag (A x) = A x)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) (ε : ℝ) :
    G.diag (U A ε x t) = U A ε x t :=
  flow_map G.diagCLM G.diag_one hA hA (fun y hy => diag_left (hd y hy)) ht hx ε

theorem Groups.take_U (hA : ContinuousOn A (Icc a b))
    (hd : ∀ x ∈ Icc a b, G.diag (A x) = A x)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) (ε : ℝ) (i : ℕ) :
    takeMat (G.part i) (U A ε x t) = U (fun x => takeMat (G.part i) (A x)) ε x t :=
  flow_map _ (takeMat_one _) hA ((takeMat _).continuous.comp_continuousOn hA)
    (fun y hy => (G.part_stable i).mul (hd y hy)) ht hx ε

namespace Terminal.data
variable (h : T.data M L g F H₀)
include h

theorem cont : ContinuousOn (T.Λ + T.errorPath) (Icc T.c T.b) :=
  h.reg.continuous.add h.errorCont

theorem diag (hx : x ∈ Icc T.c T.b) :
    T.G.diag ((T.Λ + T.errorPath) x) = (T.Λ + T.errorPath) x := by
  simp only [Pi.add_apply,errorPath,Λ,Groups.diag_add,Groups.diag_smul,h.frame.diagonal hx,
    Groups.diag_diag]

theorem Vflow (hx : x ∈ Icc T.c T.b) :
    T.V x = U (T.Λ+T.errorPath) T.ε x T.c := by
  have he : Evolves (T.Λ+T.errorPath) T.ε T.c T.b T.V := by
    apply evolves_classical h.eqs.2.1 h.sep.cb.le
    intro y hy
    have hd := (h.eqs.2.2.2.2.2 y hy).2.2.2.2
    rw [rhsV_eq] at hd
    exact hd
  rw [he.eval h.cont (left_mem_Icc.mpr h.sep.cb.le) hx,h.eqs.2.2.1,mul_one]

theorem Vdet (hx : x ∈ Icc T.c T.b) : (T.V x).det ≠ 0 := by
  rw [h.Vflow hx]
  exact det_flow h.cont (left_mem_Icc.mpr h.sep.cb.le) hx _

theorem Vratio (ht : t ∈ Icc T.c T.b) (hx : x ∈ Icc T.c T.b) :
    T.V x * (T.V t)⁻¹ = U (T.Λ+T.errorPath) T.ε x t := by
  have hc := left_mem_Icc.mpr h.sep.cb.le
  rw [h.Vflow hx,h.Vflow ht,unperturbed_eq h.cont hc ht,product_flow h.cont ht hc hx]

end Terminal.data
end Crossing
