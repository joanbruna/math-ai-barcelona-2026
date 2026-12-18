import Mathlib

-- Hands-on Lean · CRM Barcelona · 18 December 2026
-- Click on a line and look at the Infoview.

namespace Barcelona

-------------------------------------------------
-- 1. Composition of continuous functions
-------------------------------------------------

-- How would you say that f is continuous?
-- Type \R, \forall, \exists, \epsilon, \delta, \and, \circ followed by a space.

def continuous (f : ℝ → ℝ) : Prop :=
  sorry

#check continuous
#check continuous (fun x => x)

-- What did the second #check tell us? Did we prove anything?

theorem continuous_comp {f g : ℝ → ℝ}
    (hf : continuous f) (hg : continuous g) :
    continuous (g ∘ f) := by
  sorry

-- At which point do we use the continuity of g?
-- Which hypothesis do we use first?

#print axioms continuous_comp

-------------------------------------------------
-- 2. A change of coordinates
-------------------------------------------------

-- We have two functions f and g. What are the four things we need to check?

structure ChangeOfCoordinates (f g : ℝ → ℝ) : Prop where
  forward  : continuous f
  backward : continuous g
  undo     : ∀ x, g (f x) = x
  redo     : ∀ y, f (g y) = y

section
variable {f g : ℝ → ℝ} (h : ChangeOfCoordinates f g)

#check h.forward
#check h.undo
#check h.undo 3

-- What happens if we swap f and g?
theorem swap_coordinates (p : ChangeOfCoordinates f g) :
    ChangeOfCoordinates g f where
  forward  := p.backward
  backward := p.forward
  undo     := sorry
  redo     := sorry

-- If we compose two changes of coordinates, in what order do we undo them?
theorem comp_coordinates {u v : ℝ → ℝ}
    (p : ChangeOfCoordinates f g) (q : ChangeOfCoordinates u v) :
    ChangeOfCoordinates (u ∘ f) (g ∘ v) where
  forward  := continuous_comp p.forward q.forward
  backward := continuous_comp q.backward p.backward
  undo := by
    intro x
    change g (v (u (f x))) = x
    rw [q.undo, p.undo]
  redo := by
    intro y
    change u (f (g (v y))) = y
    rw [p.redo, q.redo]

-- What is the difference between the types of these two expressions?
#check ChangeOfCoordinates f g
#check Homeomorph ℝ ℝ
end

-------------------------------------------------
-- 3. Typeclasses
-------------------------------------------------

-- How does Lean know what ≤ means?
#check (2 : ℕ) ≤ 3
#check (2 : ℝ) ≤ 3
#synth LE ℕ
#synth LE ℝ

def increasing {α : Type} [LE α] (f : α → α) : Prop :=
  ∀ ⦃x y : α⦄, x ≤ y → f x ≤ f y

#check @increasing
#check increasing (fun x : ℕ => x + 1)
#check increasing (fun x : ℝ => x + 1)

-- Does this proof use transitivity? Totality?
theorem increasing_comp {α : Type} [LE α] {f g : α → α}
    (hf : increasing f) (hg : increasing g) :
    increasing (g ∘ f) := by
  intro x y hxy
  exact hg (hf hxy)

-- Now replace [Preorder α] by [LE α]. What goes wrong?
example {α : Type} [Preorder α] {x y z : α}
    (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z :=
  le_trans hxy hyz

end Barcelona

/- Solutions. Replace the four occurrences of sorry above.

1. Definition

  ∀ x : ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y : ℝ, |y - x| < δ → |f y - f x| < ε

1. Proof

  intro x ε hε
  obtain ⟨η, hη, hgη⟩ := hg (f x) ε hε
  obtain ⟨δ, hδ, hfδ⟩ := hf x η hη
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  exact hgη (f y) (hfδ y hy)

2. Inverse

  undo := p.redo
  redo := p.undo
-/
