module

public import Proofs.Twist

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Sharp
open Examples Matrix Perron
variable {m : ℕ} {A B : Mat m} {d ε x : ℝ} {u : ℝ → ℝ}

def component (v : Vec m) (k : ℕ) := if h : k < m then v ⟨k,h⟩ else 0

theorem jordan_apply (v : Vec m) (i : Fin m) :
    act (jordan m) v i = component v (i.val+1) := by
  change ∑ j, jordan m i j * v j = _
  unfold component
  split
  · rename_i h
    rw [Finset.sum_eq_single (⟨i.val+1,h⟩ : Fin m)]
    · simp [jordan]
    · intro j _ hj
      simp [jordan,show i.val+1 ≠ j.val from fun e => hj (Fin.ext e.symm)]
    · simp
  · rename_i h
    exact Finset.sum_eq_zero fun j _ => by simp [jordan,show i.val+1 ≠ j.val by omega]

theorem jordan_pow (k : ℕ) (v : Vec m) (i : Fin m) :
    act (jordan m ^ k) v i = component v (i.val+k) := by
  induction k generalizing i with
  | zero => simp [component]
  | succ k ih =>
    rw [pow_succ',act_mul,jordan_apply]
    unfold component
    split
    · rename_i h
      rw [ih,component]
      simp only [show i.val+1+k = i.val+(k+1) by omega]
    · rename_i h
      rw [dite_eq_right (by omega)]

theorem jordan_e (k l : ℕ) (h : k ≤ l) (hl : l < m) :
    act (jordan m ^ k) (coord m l) = coord m (l-k) := by
  ext i : 1
  rw [jordan_pow,component]
  simp only [coord,WithLp.ofLp_toLp]
  split_ifs <;> first | omega | simp

theorem closing_first (hm : 2 ≤ m) :
    act (closing m) (coord m 0) = coord m (m-1) := by
  let _ : NeZero m := ⟨by omega⟩
  ext i : 1
  change ∑ j, closing m i j * coord m 0 j = _
  rw [Finset.sum_eq_single (0 : Fin m)]
  · simp [coord,closing,show i.val+1 = m ↔ i.val = m-1 by omega]
  · intro j _ hj
    simp [coord,hj]
  · simp

variable {W : Submodule ℂ (Vec m)}

def stable (W : Submodule ℂ (Vec m)) (A : Mat m) : Prop :=
  ∀ v ∈ W, act A v ∈ W

theorem stable.pow (h : stable W A) (k : ℕ) : stable W (A^k) := by
  intro v hv
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ',act_mul]; exact h _ ih

theorem stable.first (h : stable W (jordan m)) (hne : W ≠ ⊥) : coord m 0 ∈ W := by
  obtain ⟨v,hv,hv'⟩ := W.ne_bot_iff.mp hne
  let s := Finset.univ.filter fun i => v i ≠ 0
  have hs : s.Nonempty := by
    by_contra hn
    exact hv' (PiLp.ext fun i => by
      by_contra hi
      exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s Fin.val hs
  have h0 := (Finset.mem_filter.mp hj).2
  have he : act (jordan m ^ j.val) v = v j • coord m 0 := by
    ext i : 1
    rw [jordan_pow,PiLp.smul_apply,smul_eq_mul]
    by_cases hi : i.val = 0
    · simp [component,coord,hi]
    simp only [coord,WithLp.ofLp_toLp,ite_eq_right hi,mul_zero,component]
    split
    · rename_i hh
      by_contra hn
      have hle := hmax ⟨i.val+j.val,hh⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
      change i.val + j.val ≤ j.val at hle
      omega
    · rfl
  exact (W.smul_mem_iff h0).mp (he ▸ h.pow j.val _ hv)

theorem stable.top (h : stable W (jordan m)) (he : coord m (m-1) ∈ W) : W = ⊤ := by
  have hall (i : Fin m) : coord m i.val ∈ W := by
    have ht := h.pow (m-1-i.val) _ he
    rw [jordan_e (m-1-i.val) (m-1) (m := m) (by omega) (by have := i.isLt;omega),show m-1-(m-1-i.val) = i.val by omega] at ht
    exact ht
  rw [Submodule.eq_top_iff']
  intro v
  have hx : v = ∑ i, v i • coord m i.val := by
    ext j : 1
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    simp [coord_apply]
  rw [hx]
  exact W.sum_mem fun i _ => W.smul_mem _ (hall i)


theorem stable.base {a : ℝ} (h : stable W (a • (1 : Mat m) + A)) :
    stable W A := by
  intro v hv
  have hh := h _ hv
  rw [act_add,smul_act,act_one] at hh
  simpa using W.sub_mem hh (W.smul_of_tower_mem a hv)

theorem drift_irred {A : Path m} {a b : ℝ} (h : irreducible A a b) (K : ℝ) :
    irreducible (drift A K) a b :=
  fun W hW => h W (fun t ht => stable.base (hW t ht))

theorem twist_irred (hm : 2 ≤ m) : irreducible (twist m) (-1) (3/2) := by
  intro W hw
  by_cases hn : W = ⊥
  · exact Or.inl hn
  right
  have hj : stable W (jordan m) := by
    simpa [twist,Q,stable] using hw (-1) (by norm_num)
  have h0 := hj.first hn
  have htw : stable W (Q m 1 * jordan m * Q m (-1)) := by
    simpa [twist,stable] using hw 0 (by norm_num)
  have hpow (k : ℕ) : (Q m 1 * jordan m * Q m (-1)) ^ k =
      Q m 1 * jordan m ^ k * Q m (-1) := by
    induction k with
    | zero => simp [Q_mul hm]
    | succ k ih =>
      rw [pow_succ,ih,pow_succ]
      simp only [mul_assoc,← mul_assoc (Q m (-1)) (Q m 1),Q_mul' hm,one_mul]
  have ht := htw.pow (m-1) _ h0
  have h1 : act (Q m (-1)) (coord m 0) = coord m 0 + coord m (m-1) := by
    rw [Q,act_sub,act_one,smul_act,closing_first hm,neg_one_smul,sub_neg_eq_add]
  have h2 : act (jordan m ^ (m-1)) (coord m 0) = 0 := by
    ext i : 1
    rw [jordan_pow]
    simp only [component,coord,WithLp.ofLp_toLp,PiLp.zero_apply]
    split_ifs <;> first | omega | rfl
  have h3 : act (jordan m ^ (m-1)) (coord m (m-1)) = coord m 0 := by
    simpa using jordan_e (m := m) (m-1) (m-1) le_rfl (by omega)
  rw [hpow,act_mul,act_mul,h1,show ∀ A : Mat m, ∀ u v, act A (u+v) = act A u + act A v
    from fun _ _ _ => map_add _ _ _,h2,h3,zero_add,Q,act_sub,act_one,smul_act,
    one_smul,closing_first hm] at ht
  exact hj.top (by simpa using W.sub_mem h0 ht)

theorem pulse_zero (h : pulse m u) : u 0 = 0 := by
  obtain ⟨a,b,ha,_,_,hh⟩ := h.2.2.2.1
  by_contra hn
  exact ha.not_ge (hh 0 (by norm_num) hn).1

theorem pulse_some (h : pulse m u) : ∃ t ∈ Icc (0:ℝ) 1, u t ≠ 0 := by
  by_contra! hn
  have he : EqOn u (fun _ => (0:ℝ)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one];exact hn
  have hi := h.2.2.2.2.1
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_zero] at hi
  exact zero_ne_one hi

theorem slow_irred (hm : 2 ≤ m) (h : pulse m u) (he : 0 < ε) (hd : ε ≤ d) :
    irreducible (slow m u (-1) d ε) (-1) (3/2) := by
  intro W hw
  by_cases hn : W = ⊥
  · exact Or.inl hn
  right
  have hj : stable W (jordan m) := by
    simpa [slow,loop,stable,pulse_zero h] using hw (-1) (by norm_num)
  have h0 := hj.first hn
  obtain ⟨t,ht,hu⟩ := pulse_some h
  have hd' := lt_of_lt_of_le he hd
  let y := t*(ε/d)-1
  have hy : y ∈ Icc (-1:ℝ) (3/2) := by
    have ht' := (mul_le_of_le_one_right ht.1 ((div_le_one hd').mpr hd)).trans ht.2
    unfold y
    constructor <;> linarith [mul_nonneg ht.1 (div_pos he hd').le]
  have hl := W.sub_mem (hw y hy _ h0) (hj _ h0)
  have heq : d/ε * (y - -1) = t := by unfold y;field_simp;ring
  rw [slow,heq,loop,act_add,add_sub_cancel_left,smul_act,closing_first hm] at hl
  exact hj.top ((W.smul_mem_iff (mul_ne_zero (pow_ne_zero m hd'.ne') hu)).mp hl)

end Sharp
end Crossing
