module

public import Proofs.Oriented

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Spectral
variable {n : ℕ} {Y X Z P : Mat n} {z w : ℂ} {v : Vec n} {s : Set ℂ}
variable {i j : ℕ} {G : Groups n} {u : Fin n → ℂ} {g : ℝ}
variable {δ M : ℝ} {k l : Fin n}

open scoped Classical


def bar (v : Vec n) : Vec n := WithLp.toLp 2 (fun i => conj (v i))

@[simp] theorem bar_bar (v : Vec n) : bar (bar v) = v := by ext i; simp [bar]
@[simp] theorem bar_zero : bar (0 : Vec n) = 0 := by ext i; simp [bar]
theorem bar_ne (h : v ≠ 0) : bar v ≠ 0 := by
  intro he
  apply h
  simpa using congrArg bar he

theorem bar_act (Y : Mat n) (v : Vec n) :
    act (conjugate n Y) (bar v) = bar (act Y v) := by
  ext i
  change (∑ j, conj (Y i j) * conj (v j)) = conj (∑ j, Y i j * v j)
  rw [map_sum]
  simp only [map_mul]

theorem bar_act_real (hr : realMat Y) (v : Vec n) :
    act Y (bar v) = bar (act Y v) := by
  simpa only [(conjugate_fixed _).mpr hr] using bar_act Y v

theorem eigen_simple (h : simple Y δ) (hz : z ∈ roots Y) (hv : v ∈ space Y z) :
    act Y v = z • v := by
  have he := kill hv
  rw [(h z hz).1,pow_one,act_sub,act_smul,act_one,sub_eq_zero] at he
  exact he

theorem bar_eigen (hr : realMat Y) (h : act Y v = z • v) :
    act Y (bar v) = conj z • bar v := by
  rw [bar_act_real hr,h]
  ext i
  simp [bar]

theorem pole_bar (hG : G.valid) (hg : 0 < g) (hy : Y ∈ pairRegion G M g δ)
    (k : Fin n) :
    conjugate n (poleProject G k Y) = poleProject G (mate hG k) Y := by
  obtain ⟨u,hu,ho,hm⟩ := oriented hG hg hy
  have h := conj_label hG hg hy.1.2 hy.2.1 hy.2.2.2 hu ho
  have hp (k l : Fin n) (v : Vec n) (hv : v ∈ space Y (u l)) :
      act (poleProject G k Y) v = if l = k then v else 0 := by
    rw [poleProject,project _ (hu.mem l) hv]
    simp only [sector_of_label hG hg hy hu hm]
  apply test Y
  intro z hz v hv
  rw [←hu, Multiset.mem_map] at hz
  obtain ⟨l,_,rfl⟩ := hz
  have hv' := eigen_mem (bar_eigen hy.2.1 (eigen_simple hy.2.2.1 (hu.mem l) hv))
  rw [h l] at hv'
  rw [hp _ _ _ hv,← bar_bar v,bar_act,hp _ _ _ hv']
  have he : mate hG l = k ↔ l = mate hG k :=
    ⟨fun hh => by rw [← hh,mate_mate],fun hh => by rw [hh,mate_mate]⟩
  simp only [he,bar_bar]
  split <;> simp

def column (k : Fin n) : Mat n := Matrix.diagonal fun l => if l = k then 1 else 0

theorem column_orthogonal (n : ℕ) :
    orthogonal Finset.univ (column (n := n)) := by
  intro i _ j _
  ext k l
  rw [column,column,Matrix.diagonal_mul]
  by_cases he : i = j
  · subst j
    by_cases hk : k = i <;> by_cases hl : k = l <;> simp [hk,hl]
  rw [ite_eq_right he, Matrix.zero_apply]
  by_cases hk : k = i
  · by_cases hl : k = l
    · subst l; simp [hk,he]
    simp [hl]
  simp [hk]

theorem col_right (X : Mat n) (k l : Fin n) :
    colVec (X * column k) l = if l = k then colVec X l else 0 := by
  ext i
  change (X * column k) i l = _
  rw [column,Matrix.mul_diagonal]
  split <;> simp [colVec]

theorem col_compatible :
    compatible Finset.univ (poleProject G) column Y X ↔
      ∀ k l, act (poleProject G k Y) (colVec X l) = if l = k then colVec X l else 0 := by
  constructor
  · intro h k l
    rw [← col_mul,h k (Finset.mem_univ _),col_right]
  intro h k _
  ext i l
  exact congrArg (fun v : Vec n => v i) ((h k l).trans (col_right X k l).symm)

theorem rebase_col (G : Groups n) (X Y : Mat n) (k : Fin n) :
    colVec (rebase Finset.univ (poleProject G) column X Y) k =
      act (poleProject G k Y) (colVec X k) := by
  have h : ∀ f : Fin n → Mat n, colVec (∑ j, f j) k = ∑ j, colVec (f j) k := by
    intro f
    ext i
    simp [colVec]
  rw [rebase,h]
  simp only [col_right,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [col_mul]


theorem pole_det (h : compatible Finset.univ (poleProject G) column Y X)
    (hn : ∀ k, colVec X k ≠ 0) : X.det ≠ 0 := by
  intro hd
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  apply hv
  funext k
  by_contra hh
  apply hn k
  ext j
  have h₁ := congrArg (fun f : Fin n → ℂ => (poleProject G k Y *ᵥ f) j) he
  simp only [Matrix.mulVec_mulVec,h _ (Finset.mem_univ _),Matrix.mulVec_zero] at h₁
  change (∑ l, (X * column k) j l * v l) = 0 at h₁
  rw [Finset.sum_eq_single k] at h₁
  · rw [column,Matrix.mul_diagonal,ite_eq_left rfl,mul_one] at h₁
    exact (mul_eq_zero.mp h₁).resolve_right hh
  · intro l _ hl
    simp [column,Matrix.mul_diagonal,hl]
  simp

def partners (G : Groups n) (X : Mat n) : Prop :=
  ∀ k l, k ≠ l → G.group k = G.group l → colVec X k = bar (colVec X l)

theorem rebase_partners (hG : G.valid) (hg : 0 < g) (hy : Y ∈ pairRegion G M g δ)
    (h : partners G X) : partners G (rebase Finset.univ (poleProject G) column X Y) := by
  intro k l hne he
  have hm := (hy.2.2.2.either hG he).resolve_left hne
  rw [rebase_col,rebase_col,h _ _ hne he,hm,← pole_bar hG hg hy l,bar_act]

theorem partners.mul (hr : realMat Z) (h : partners G X) : partners G (Z * X) := by
  intro k l hne he
  rw [col_mul,col_mul,h k l hne he,bar_act_real hr]

end Spectral
end Crossing

