import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PhaseRecovery
namespace Encoding

variable {d : ℕ}

def code (B : ℤ) : (Fin d → ℤ) →+ ℤ where
  toFun x := ∑ i : Fin d, x i * (6*B+1)^i.val
  map_zero' := by simp
  map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]

theorem code_succ (B : ℤ) (x : Fin (d+1) → ℤ) :
    code B x = x 0 + (6*B+1)*code B (fun i : Fin d => x i.succ) := by
  change (∑ i : Fin (d+1), x i * (6*B+1)^i.val) =
    x 0 + (6*B+1)*(∑ i : Fin d, x i.succ * (6*B+1)^i.val)
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

theorem code_kernel {B : ℤ} (hB : 1 ≤ B) (x : Fin d → ℤ)
    (hx : ∀ i, |x i| ≤ 6 * B) : code B x = 0 ↔ x = 0 := by
  refine ⟨fun he => ?_, fun h => h ▸ map_zero _⟩
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [code_succ] at he
    let y : Fin n → ℤ := fun i => x i.succ
    have h0 := abs_le.mp (hx 0)
    have hy : code B y = 0 := by
      change x 0 + (6*B+1) * code B y = 0 at he
      rcases lt_trichotomy (code B y) 0 with h | h | h
      · have : code B y ≤ -1 := by omega
        nlinarith
      · exact h
      · have : 1 ≤ code B y := by omega
        nlinarith
    have hy' : y = 0 := ih y (fun i => hx i.succ) hy
    change x 0 + (6*B+1) * code B y = 0 at he
    rw [hy, mul_zero, add_zero] at he
    funext i
    refine Fin.cases he (fun k => ?_) i
    exact congrFun hy' k

def Box (B : ℤ) (X : Finset (Fin d → ℤ)) : Prop := ∀ x ∈ X, ∀ i, |x i| ≤ B

theorem code_sum_zero {B : ℤ} (hB : 1 ≤ B) {ι : Type*} (s : Finset ι)
    (hs : s.card ≤ 6) (x : ι → Fin d → ℤ) (hx : ∀ j ∈ s, ∀ i, |x j i| ≤ B) :
    (∑ j ∈ s, code B (x j)) = 0 ↔ (∑ j ∈ s, x j) = 0 := by
  rw [← map_sum]
  apply code_kernel hB
  intro i
  let pr : (Fin d → ℤ) →+ ℤ :=
    { toFun := fun v => v i, map_zero' := rfl, map_add' := by intros; rfl }
  change |pr (∑ j ∈ s, x j)| ≤ 6 * B
  rw [map_sum]
  calc
    _ ≤ ∑ j ∈ s, |x j i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ s, B := Finset.sum_le_sum fun j hj => hx j hj i
    _ = (s.card : ℤ)*B := by simp
    _ ≤ 6 * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by omega)

open Finset

/-- A radius read from the input, including for empty sets and dimension zero. -/
def radius (S : Finset (Fin d → ℤ)) : ℤ :=
  max 1 ((S.sup fun x => univ.sup fun i => (x i).natAbs : ℕ) : ℤ)

theorem radius_pos (S : Finset (Fin d → ℤ)) : 1 ≤ radius S := le_max_left _ _

theorem box_radius (S : Finset (Fin d → ℤ)) : Box (radius S) S := by
  intro x hx i
  have hi : (x i).natAbs ≤ univ.sup (fun k => (x k).natAbs) :=
    le_sup (f := fun k => (x k).natAbs) (mem_univ i)
  have hx' := le_sup (f := fun y : Fin d → ℤ => univ.sup fun k => (y k).natAbs) hx
  rw [← Int.natCast_natAbs]
  exact (Int.ofNat_le.mpr (hi.trans hx')).trans (le_max_right _ _)

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Sums of three elements, allowing repetitions. -/
def sums (S : Finset G) : Set G := {t | ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = t}

theorem code_inj_sums {B : ℤ} {S : Finset (Fin d → ℤ)} (hB : 1 ≤ B) (hS : Box B S) :
    Set.InjOn (code B) (sums S) := by
  rintro _ ⟨a,ha,b,hb,c,hc,rfl⟩ _ ⟨e,he,f,hf,g,hg,rfl⟩ hx
  rw [← sub_eq_zero, ← map_sub] at hx
  rw [← sub_eq_zero]
  apply (code_kernel hB _ ?_).mp hx
  intro i
  have ha' := abs_le.mp (hS a ha i)
  have hb' := abs_le.mp (hS b hb i)
  have hc' := abs_le.mp (hS c hc i)
  have he' := abs_le.mp (hS e he i)
  have hf' := abs_le.mp (hS f hf i)
  have hg' := abs_le.mp (hS g hg i)
  rw [abs_le]
  simp only [Pi.sub_apply, Pi.add_apply]
  omega

variable {S X Z : Finset G} {f : G →+ H}

theorem map_pair_eq (hf : Set.InjOn f (sums S)) {a b c e : G}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (he : e ∈ S) :
    f a + f b = f c + f e ↔ a + b = c + e := by
  constructor
  · intro h
    apply add_right_cancel (b := a)
    exact hf ⟨a,ha,b,hb,a,ha,rfl⟩ ⟨c,hc,e,he,a,ha,rfl⟩ (by simp only [map_add, h])
  · intro h
    rw [← map_add, ← map_add, h]

theorem map_inj (hf : Set.InjOn f (sums S)) : Set.InjOn f ↑S := by
  intro x hx y hy h
  have he := (map_pair_eq hf hx hx hy hx).mp (by rw [h])
  exact add_right_cancel he

theorem code_card {B : ℤ} {S : Finset (Fin d → ℤ)} (hB : 1 ≤ B) (hS : Box B S) :
    (S.image (code B)).card = S.card :=
  card_image_of_injOn (map_inj (code_inj_sums hB hS))

/-- Axis embedding for the reverse dimension transfer. -/
def axis (i : Fin d) : ℤ →+ (Fin d → ℤ) where
  toFun n j := if j = i then n else 0
  map_zero' := by funext j; simp
  map_add' := by intro a b; funext j; by_cases h : j = i <;> simp [h]

theorem axis_injective (i : Fin d) : Function.Injective (axis i) := by
  intro a b h
  simpa [axis] using congrFun h i

end Encoding
end PhaseRecovery
