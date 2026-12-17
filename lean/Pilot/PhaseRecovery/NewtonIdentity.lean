import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.LinearCombination

namespace PhaseRecovery.Switch

/-- The degree-three Newton identities, without division in the coefficient ring. -/
theorem newton_hit_int (a b c x y z : ℤ)
    (h₁ : a+b+c = x+y+z) (h₂ : a^2+b^2+c^2 = x^2+y^2+z^2)
    (h₃ : a^3+b^3+c^3 = x^3+y^3+z^3) : a=x ∨ a=y ∨ a=z := by
  have ep : a*b+a*c+b*c = x*y+x*z+y*z := by
    have h : 2*(a*b+a*c+b*c) = 2*(x*y+x*z+y*z) := by
      linear_combination (a+b+c+x+y+z)*h₁ - h₂
    exact mul_left_cancel₀ (by decide) h
  have ee : a*b*c = x*y*z := by
    have h : 3*(a*b*c) = 3*(x*y*z) := by
      linear_combination h₃ - ((a+b+c)^2+(a+b+c)*(x+y+z)+(x+y+z)^2)*h₁ +
        3*((a*b+a*c+b*c)*h₁+(x+y+z)*ep)
    exact mul_left_cancel₀ (by decide) h
  have h : (a-x)*(a-y)*(a-z) = 0 := by
    linear_combination a^2*h₁ - a*ep + ee
  simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using h

theorem newton_hit (a b c x y z : ℕ) (h₁ : a+b+c = x+y+z)
    (h₂ : a^2+b^2+c^2 = x^2+y^2+z^2) (h₃ : a^3+b^3+c^3 = x^3+y^3+z^3) :
    a=x ∨ a=y ∨ a=z := by
  have h := newton_hit_int a b c x y z (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    (by exact_mod_cast h₃)
  exact_mod_cast h


end PhaseRecovery.Switch
