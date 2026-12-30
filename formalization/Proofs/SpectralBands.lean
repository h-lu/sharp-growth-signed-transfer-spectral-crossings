module

public import Proofs.GroupFlow

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}

namespace BlockFlows
open Real
variable {E V : Path n}

def high (G : Groups n) (A : Path n) (i : ℕ) (x t : ℝ) :=
  ∫ y in t..x, alpha (A y) (G.before i).card

def low (G : Groups n) (A : Path n) (i : ℕ) (x t : ℝ) :=
  ∫ y in t..x, alpha (A y) (G.q i - 1)

def bands (G : Groups n) (A V : Path n) (c b ε R : ℝ) : Prop :=
  intervalPairs c b fun x t => ∀ i < G.count,
    ‖block G (V x * (V t)⁻¹) i‖ ≤ exp ((high G A i x t+R)/ε) ∧
    ‖block G (V t * (V x)⁻¹) i‖ ≤ exp ((-low G A i x t+R)/ε)

theorem endpoints (hg : G.valid) (hi : i < G.count)
    (hp : spectralFrame G A P c b F) (ht : t ∈ Icc c b) (hx : x ∈ Icc t b) :
    let B := fun u => takeMat (G.part i) (conjugated A P u)
    S B 1 x t = high G A i x t ∧ S (dual B) 1 x t = -low G A i x t := by
  have hd : 0 < (G.part i).card := hg.size_pos hi
  let _ : NeZero (G.part i).card := ⟨hd.ne'⟩
  have hs : uIcc t x ⊆ Icc c b := by rw [uIcc_of_le hx.1];exact Icc_subset_Icc ht.1 hx.2
  constructor
  · apply intervalIntegral.integral_congr
    intro y hy
    dsimp only
    rw [sigma_one]
    simpa using hp.alpha hi (hs hy) (hg.size_pos hi)
  unfold low
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro y hy
  have hh : G.size i - 1 < G.size i := Nat.sub_lt hd (by norm_num)
  have he : (G.before i).card + (G.size i-1) = G.q i - 1 := by
    rw [Groups.q_eq,Nat.add_sub_assoc (hg.size_pos hi)]
  simp only [sigma_one,dual,alpha_dual]
  exact congrArg Neg.neg ((hp.alpha hi (hs hy) hh).trans (by rw [he]))

theorem estimate.reverse {B : Path n}
    (hu : estimate n m M L ρ K C ε) (ha : admissible m 1 M L ρ c b B)
    (hc : ContinuousOn E (Icc c b)) (hb : ∀ y ∈ Icc c b, ‖E y‖ ≤ K*ε)
    (ht : t ∈ Icc c b) (hx : x ∈ Icc t b) :
    ‖U (B+E) ε t x‖ ≤ exp ((S (dual B) 1 x t + C*scale m 1 ε)/ε) := by
  have h' : admissible m 1 M L ρ c b (dual B) :=
    ⟨ha.1,ha.2.1,ha.2.2.1.dual,fun y hy => (ha.2.2.2 y hy).dual⟩
  have he : ∀ y ∈ Icc c b, ‖dual E y‖ ≤ K*ε := fun y hy => by simpa [dual] using hb y hy
  have hi : dual (B+E) = dual B + dual E := by ext; simp [dual,add_comm]
  have hI := cont_int (ha.2.2.1.continuous.add hc) ha.1
  rw [← backward_eq ha.1 hI (iw ht) (iw (show x ∈ Icc c b from ⟨ht.1.trans hx.1,hx.2⟩)),
    backward,norm_star,hi]
  exact hu _ _ _ _ h' hc.star.neg he t ht x hx

theorem bound (ha : separated G A a c b M L g) (hp : spectralFrame G A P c b F)
    (hm : m ∈ Icc 1 n)
    (hcap : G.largest ≤ m ∨ ∀ y ∈ Icc c b, diskCap m ρ (A y))
    (hu : uniform n (baseCost |M| |F|) |L| ρ K C ε)
    (he : ContinuousOn E (Icc c b)) (hb : ∀ t ∈ Icc c b, ‖E t‖ ≤ K*ε)
    (hdiag : ∀ t ∈ Icc c b, G.diag (E t) = E t)
    (hV : ∀ t ∈ Icc c b, ∀ x ∈ Icc c b,
      V x * (V t)⁻¹ = U (conjugated A P + E) ε x t) :
    bands G A V c b ε (C*scale m 1 ε) := by
  intro t ht x hx i hi
  let I := G.part i
  have hx' : x ∈ Icc c b := ⟨ht.1.trans hx.1,hx.2⟩
  let _ : Nonempty I := ha.groups.nonempty hi
  let B := fun y => takeMat I (conjugated A P y)
  let W := fun y => takeMat I (E y)
  have hh : admissible m 1 (baseCost |M| |F|) |L| ρ c b B := by
    refine ⟨ha.cb.le,ha.length'.trans (le_abs_self _),(frame_reg ha hp).take _,?_⟩
    intro y hy
    rcases hcap with h|h
    · exact fun z => (diskCap.full _ ρ z).trans ((Groups.size_largest hi).trans h)
    exact hp.cap ha.groups hi hy (h y hy)
  have htB : ContinuousOn W (Icc c b) := (takeMat I).continuous.comp_continuousOn he
  have htW : ∀ y ∈ Icc c b, ‖W y‖ ≤ K*ε := fun y hy =>
    (takeMat_le _).trans (hb y hy)
  have hf (z) (hz : z ∈ Icc c b) (w) (hw : w ∈ Icc c b) :
      ‖block G (V z * (V w)⁻¹) i‖ = ‖U (B+W) ε z w‖ := by
    have hg (y) (hy : y ∈ Icc c b) :
        G.diag ((conjugated A P + E) y) = (conjugated A P + E) y := by
      rw [Pi.add_apply,Groups.diag_add,hp.diagonal hy,hdiag y hy]
    have hw' : (fun y => takeMat I ((conjugated A P + E) y)) = B+W := by
      funext y
      simp [B,W]
    rw [block,hV w hw z hz,← norm_takeMat,
      Groups.take_U ((frame_reg ha hp).continuous.add he) hg hw hz,hw']
  have h := hu I.card ⟨ha.groups.size_pos hi,G.size_le i⟩ m hm
  have hh' : S B 1 x t = high G A i x t ∧ S (dual B) 1 x t = -low G A i x t :=
    endpoints ha.groups hi hp ht hx
  rw [hf x hx' t ht,hf t ht x hx',← hh'.1,← hh'.2]
  exact ⟨h _ _ _ _ hh htB htW t ht x hx,h.reverse hh htB htW ht hx⟩

end BlockFlows
end Crossing
