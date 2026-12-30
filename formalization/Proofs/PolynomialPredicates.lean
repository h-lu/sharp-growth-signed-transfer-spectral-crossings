module

public import Proofs.MatrixCount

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

def more (c : Ω → ι → ℝ) (κ : Type) (z : Ω × (κ → ℝ)) : ι ⊕ κ → ℝ := Sum.elim (c z.1) z.2

def test (c : Ω → ι → ℝ) (p : Ω → Prop) := PolynomialSignSet c {x | p x}

def scalar (c : Ω → ι → ℝ) (f : Ω → ℝ) :=
  ∃ p : MvPolynomial ι ℝ, ∀ x, f x = MvPolynomial.eval (c x) p

namespace test
variable {p q : Ω → Prop}

theorem congr (h : test c p) (he : ∀ x, p x ↔ q x) : test c q := funext
  (fun x => propext (he x)) ▸ h

theorem and (hp : test c p) (hq : test c q) : test c (fun x => p x ∧ q x) :=
  PolynomialSignSet.inter hp hq

theorem neg (hp : test c p) : test c (fun x => ¬p x) := PolynomialSignSet.compl hp

theorem imp (hp : test c p) (hq : test c q) : test c (fun x => p x → q x) :=
  (hp.and hq.neg).neg.congr fun _ => by tauto

theorem all [Finite κ] {p : Ω → κ → Prop} (hp : ∀ i, test c (fun x => p x i)) :
    test c (fun x => ∀ i, p x i) :=
  PolynomialSignSet.forall_finite (fun i x => p x i) hp

theorem ex [Finite κ] {p : Ω → (κ → ℝ) → Prop}
    (h : test (more c κ) (fun z => p z.1 z.2)) :
    test c (fun x => ∃ u, p x u) :=
  polynomialSignSet_projection_finite (A := {z | p z.1 z.2}) h

theorem every [Finite κ] {p : Ω → (κ → ℝ) → Prop}
    (h : test (more c κ) (fun z => p z.1 z.2)) :
    test c (fun x => ∀ u, p x u) :=
  (ex (p := fun x y => ¬p x y) h.neg).neg.congr fun _ => by simp

theorem exMat {p : Ω → Mat n → Prop}
    (h : test (more c (Slot n)) (fun z => p z.1 (readMat z.2))) :
    test c (fun x => ∃ v, p x v) := by
  apply (ex (p := fun x y => p x (readMat y)) h).congr
  intro x
  exact ⟨fun ⟨y,hy⟩ => ⟨_,hy⟩,fun ⟨v,hv⟩ => ⟨coordinates v,by simpa⟩⟩

theorem allMat {p : Ω → Mat n → Prop}
    (h : test (more c (Slot n)) (fun z => p z.1 (readMat z.2))) :
    test c (fun x => ∀ v, p x v) :=
  (exMat (p := fun x y => ¬p x y) h.neg).neg.congr fun _ => by simp

theorem allReal {p : Ω → ℝ → Prop}
    (h : test (more c Unit) (fun z => p z.1 (z.2 ()))) :
    test c (fun x => ∀ v, p x v) :=
  (every (p := fun x y => p x (y ())) h).congr fun _ =>
    ⟨fun h t => h (fun _ => t),fun h y => h (y ())⟩

end test

namespace scalar
variable {f g : Ω → ℝ}

theorem coord (c : Ω → ι → ℝ) (i : ι) : scalar c (fun x => c x i) :=
  ⟨MvPolynomial.X i,fun _ => (MvPolynomial.eval_X _).symm⟩

theorem arg (c : Ω → ι → ℝ) (k : κ) :
    scalar (more c κ) (fun z => z.2 k) := coord _ (Sum.inr k)

theorem lift (hf : scalar c f) (κ : Type) : scalar (more c κ) (fun z => f z.1) := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨MvPolynomial.rename Sum.inl p,?_⟩
  intro x
  rw [MvPolynomial.eval_rename]
  exact hp x.1

theorem const (x : ℝ) : scalar c (fun _ => x) := ⟨MvPolynomial.C x,by simp⟩

theorem add (hf : scalar c f) (hg : scalar c g) : scalar c (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,fun x => by simp only [map_add,hp,hq]⟩

theorem sub (hf : scalar c f) (hg : scalar c g) : scalar c (fun x => f x - g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q,fun x => by simp only [map_sub,hp,hq]⟩

theorem mul (hf : scalar c f) (hg : scalar c g) : scalar c (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun x => by simp only [map_mul,hp,hq]⟩

theorem sum [Fintype κ] (f : Ω → κ → ℝ) (h : ∀ k, scalar c (fun x => f x k)) :
    scalar c (fun x => ∑ k, f x k) := by
  choose p hp using h
  exact ⟨∑ k, p k,fun x => by simp only [map_sum,hp]⟩

theorem eq (hf : scalar c f) (hg : scalar c g) : test c (fun x => f x = g x) := by
  obtain ⟨p,hp⟩ := hf.sub hg
  exact test.congr (p := fun x => MvPolynomial.eval (c x) p = 0)
    (.zero p) (fun x => by rw [← hp x,sub_eq_zero])

theorem le (hf : scalar c f) (hg : scalar c g) : test c (fun x => f x ≤ g x) := by
  obtain ⟨p,hp⟩ := hf.sub hg
  exact test.congr (p := fun x => ¬ 0 < MvPolynomial.eval (c x) p)
    (.compl (.positive p)) (fun x => by rw [← hp x,not_lt,sub_nonpos])

end scalar
end Algebraic
end Crossing
