import Mathlib

-- Hands-on Lean · CRM Barcelona · 18 December 2026

namespace Barcelona

-------------------------------------------------
-- 1. Continuity at a point and composition
-------------------------------------------------

def continuous_at (f : ℝ → ℝ) (x : ℝ) : Prop :=
  sorry

#check continuous_at
#check continuous_at (fun x => x) 0

theorem continuous_at_comp (f g : ℝ → ℝ) (x : ℝ)
    (hf : continuous_at f x) (hg : continuous_at g (f x)) :
    continuous_at (g ∘ f) x := by
  sorry

#print axioms continuous_at_comp

-------------------------------------------------
-- 2. A change of coordinates
-------------------------------------------------

structure ChangeOfCoordinates (f g : ℝ → ℝ) : Prop where
  forward  : ∀ x, continuous_at f x
  backward : ∀ y, continuous_at g y
  undo     : ∀ x, g (f x) = x
  redo     : ∀ y, f (g y) = y

section
variable (f g : ℝ → ℝ) (h : ChangeOfCoordinates f g)

#check h.forward
#check h.undo
#check h.undo 3

theorem swap_coordinates (p : ChangeOfCoordinates f g) :
    ChangeOfCoordinates g f where
  forward  := p.backward
  backward := p.forward
  undo     := sorry
  redo     := sorry

theorem comp_coordinates (u v : ℝ → ℝ)
    (p : ChangeOfCoordinates f g) (q : ChangeOfCoordinates u v) :
    ChangeOfCoordinates (u ∘ f) (g ∘ v) where
  forward  := fun x => continuous_at_comp f u x (p.forward x) (q.forward (f x))
  backward := fun y => continuous_at_comp v g y (q.backward y) (p.backward (v y))
  undo := by
    intro x
    change g (v (u (f x))) = x
    rw [q.undo, p.undo]
  redo := by
    intro y
    change u (f (g (v y))) = y
    rw [p.redo, q.redo]

#check ChangeOfCoordinates f g
#check Homeomorph ℝ ℝ
end

-------------------------------------------------
-- 3. The sharp bits of Lean
-------------------------------------------------

#eval (3 / 2 : ℕ)
#eval (2 - 3 : ℕ)
#eval (3 / 0 : ℚ)

section
open MeasureTheory Real Filter
open scoped Topology

example (h : ¬ Integrable (fun x : ℝ => sin x / x)) :
    (∫ x : ℝ, sin x / x) = 0 :=
  integral_undef h

def dirichlet_integral : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ R ≥ R₀,
    |(∫ x in -R..R, sin x / x) - π| < ε

def dirichlet_integral_filters : Prop :=
  Tendsto (fun R : ℝ => ∫ x in -R..R, sin x / x)
    atTop (𝓝 π)

end

-------------------------------------------------
-- 4. Typeclasses
-------------------------------------------------

#check (2 : ℕ) ≤ 3
#check (2 : ℝ) ≤ 3
#synth LE ℕ
#synth LE ℝ

def increasing (α : Type) [LE α] (f : α → α) : Prop :=
  ∀ x y : α, x ≤ y → f x ≤ f y

#check increasing
#check increasing ℕ (fun x => x + 1)
#check increasing ℝ (fun x => x + 1)

theorem increasing_comp (α : Type) [LE α] (f g : α → α)
    (hf : increasing α f) (hg : increasing α g) :
    increasing α (g ∘ f) := by
  intro x y hxy
  have h : f x ≤ f y := hf x y hxy
  exact hg (f x) (f y) h

example (α : Type) [Preorder α] (x y z : α)
    (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z :=
  le_trans hxy hyz

-- Magma, semigroup, monoid, group, commutative group

section
variable (G : Type) [CommGroup G] (x y z : G)

#synth Mul G
#check x * y

#synth Semigroup G
#check mul_assoc x y z

#synth Monoid G
#check one_mul x

#synth Group G
#check inv_mul_cancel x

#synth CommGroup G
#check mul_comm x y

end

end Barcelona
