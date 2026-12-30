module

public import Proofs.OptimalFrame

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {P F : Mesh} {p : ℕ → ℕ} {A Q Y : Path n} {X Z : Mat n}
  {v : Vec n} {a b t x y l h ε r s M L K H B C D R : ℝ}
open Real Matrix

namespace Algebraic
open OAI.Release061 OAI.Release061.SignElimination
variable {Ω ι κ : Type} {c : Ω → ι → ℝ}

theorem frame_test {U V : Ω → Mat n} (hu : array c U) (hv : array c V) (H : ℝ) :
    test c (fun x => frame H (U x) (V x)) :=
  (hu.in_box H).and ((hv.in_box H).and ((hu.mul hv).eq_const _))

theorem optimal_test {Z S : Ω → Mat n} (hz : array c Z) (hs : array c S) (H : ℝ) (j : ℕ) :
    test c (fun x => optimal H j (Z x) (S x)) := by
  unfold optimal
  apply test.exMat
  have ht := array.read c n
  apply (frame_test (hs.lift _) ht H).and
  apply test.allMat
  have hu := array.read (more c (Slot n)) n
  apply test.allMat
  have hv := array.read (more (more c (Slot n)) (Slot n)) n
  apply test.allReal
  have hr := scalar.arg (more (more (more c (Slot n)) (Slot n)) (Slot n)) ()
  apply (frame_test ((hu.lift _).lift _) (hv.lift _) H).imp
  have hZ := (((hz.lift (Slot n)).lift (Slot n)).lift (Slot n)).lift Unit
  apply (((((hu.lift _).lift _).mul hZ).mul (hv.lift _)).dissipates j hr).imp
  have hS := (((hs.lift (Slot n)).lift (Slot n)).lift (Slot n)).lift Unit
  exact ((hS.mul hZ).mul (((ht.lift _).lift _).lift _)).dissipates j hr

theorem optimal_choice [NeZero n] (hH : 1 ≤ H) (hj : j ≤ n) :
    ∃ Y : Mat n → Mat n, (∀ Z, optimal H j Z (Y Z)) ∧
      ∀ s, PolynomialSignSet curveTest {w : Mat n × ℝ | w.2 ≤ coordinates (Y w.1) s} := by
  let A := {w : Mat n × (Slot n → ℝ) | optimal H j w.1 (readMat w.2)}
  have he (Z : Mat n) : ∃ y, (Z,y) ∈ A := by
    obtain ⟨S,hS⟩ := optimal_exists hH hj Z
    exact ⟨coordinates S,by simpa [A]⟩
  obtain ⟨f,hf,hgraph⟩ := polynomialSignSet_choice_finite (c := coordinates) (A := A)
    (optimal_test (array.self n |>.lift _) (array.read _ _) H j)
  refine ⟨fun Z => readMat (f Z),fun Z => hf Z (he Z),?_⟩
  intro s
  let p (w : Mat n × ℝ) (u : Slot n → ℝ) := ((∃ y, (w.1,y) ∈ A) ∧ u = f w.1) ∧ w.2 ≤ u s
  have h : test curveTest (fun w => ∃ u, p w u) := by
    apply test.ex
    unfold p
    apply test.and
    · exact hgraph.coordinate_preimage (d := more (curveTest (n := n)) (Slot n))
        (fun z => (z.1.1,z.2)) (Sum.map Sum.inl id)
        (by intro z i;cases i <;> rfl)
    exact ((scalar.coord (curveTest (n := n)) (Sum.inr ())).lift _).le (scalar.arg _ s)
  apply h.congr (q := fun w => w.2 ≤ coordinates (readMat (f w.1)) s)
  intro w
  rw [coordinates_read]
  exact ⟨fun ⟨u,⟨_,hu⟩,hh⟩ => hu ▸ hh,fun hh => ⟨f w.1,⟨he _,rfl⟩,hh⟩⟩

theorem optimal_variation [NeZero n] (hH : 1 ≤ H) (hj : j ≤ n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (P : Mesh) (p : ℕ → ℕ) (Q : Path n) (a b : ℝ),
      pieces P p Q a b → ∃ Y : Path n, (∀ x, optimal H j (Q x) (Y x)) ∧
      ∀ (k : ℕ) (u : ℕ → ℝ), StrictMonoOn u (Icc 0 k) → (∀ i ≤ k, u i ∈ Icc a b) →
        variation Y u k ≤ D*(1+pieceCost P p) := by
  obtain ⟨f,hf,hg⟩ := optimal_choice hH hj
  obtain ⟨C,hC,hc⟩ := matrix_count hg (zero_le_one.trans hH)
  refine ⟨C,hC,fun P p Q a b hp => ⟨fun x => f (Q x),fun x => hf _,?_⟩⟩
  apply hc P p Q a b hp
  exact fun x _ => ⟨(hf (Q x)).choose_spec.1.1,fun _ _ => Iff.rfl⟩

end Algebraic
end Crossing
