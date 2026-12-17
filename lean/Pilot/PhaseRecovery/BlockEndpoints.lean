import Pilot.PhaseRecovery.BlockUnion

open Finset
namespace PhaseRecovery.Blocks

theorem offset_zero (r : ℕ) : offset r 0 = 0 := by simp [offset,Direct.mark]

theorem member {r i : ℕ} {τ : ℕ → Fin 3} {b : Bool} {y : ℤ} (hi : i < r) (hy : y ∈ low b (τ i)) :
    offset r i + y ∈ assemble b r τ :=
  mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_image_of_mem _ hy⟩

theorem first_gap {r : ℕ} {τ : ℕ → Fin 3} (hfirst : τ 0 = 0) (x : ℤ) (hx : x ∈ assemble false r τ)
    (hx' : x < 4) : x = 0 := by
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
  have hb := tile_bounds h
  by_cases he : i = 0
  · subst i
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    rw [hfirst] at hy
    simp [low] at hy
    rw [offset_zero] at hx' ⊢
    omega
  · have hg := gap r (show 0 < i by omega)
    rw [offset_zero] at hg
    omega

theorem last_bound {r : ℕ} {τ : ℕ → Fin 3} (hlast : τ (r-1) = 2) (x : ℤ)
    (hx : x ∈ assemble false r τ) : x ≤ offset r (r-1)+6 := by
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
  have hi' := mem_range.mp hi
  have hb := tile_bounds h
  by_cases he : i = r-1
  · subst i
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    rw [hlast] at hy
    simp [low] at hy
    omega
  · have hg := gap r (show i < r-1 by omega)
    omega

theorem inequivalent (r : ℕ) (τ : ℕ → Fin 3) (hr : 0 < r) (hfirst : τ 0 = 0) (hlast : τ (r-1) = 2) :
    ¬ Congruent (assemble false r τ) (assemble true r τ) := by
  have hz (b : Bool) : (0:ℤ) ∈ assemble b r τ := by
    have h := member (τ := τ) (b := b) (y := 0) hr (by rw [hfirst]; cases b <;> decide)
    simpa [offset_zero] using h
  have hone : (1:ℤ) ∈ assemble true r τ := by
    have h := member (τ := τ) (b := true) (y := 1) hr (by rw [hfirst]; decide)
    simpa [offset_zero] using h
  rintro ⟨a,h|h⟩
  · have ha : a ∈ assemble false r τ := by rw [h]; exact mem_image.mpr ⟨0,hz true,add_zero _⟩
    have ha' := (coordinate_bound _ _ _ _ ha).1
    have hzero := hz false
    rw [h] at hzero
    obtain ⟨y,hy,he⟩ := mem_image.mp hzero
    have hy' := (coordinate_bound _ _ _ _ hy).1
    have h₁ : (1:ℤ) ∈ assemble false r τ := by rw [h]; exact mem_image.mpr ⟨1,hone,by omega⟩
    have := first_gap hfirst 1 h₁ (by decide)
    omega
  · have ha : a ∈ assemble false r τ := by rw [h]; exact mem_image.mpr ⟨0,hz true,sub_zero _⟩
    have ha' := last_bound hlast a ha
    have he (y : ℤ) (hy : y ∈ low true 2) : a-(offset r (r-1)+y) ∈ assemble false r τ := by
      rw [h]
      exact mem_image_of_mem _ (member (show r-1 < r by omega) (by rwa [hlast]))
    have h₆ := (coordinate_bound _ _ _ _ (he 6 (by decide))).1
    have h₃ := first_gap hfirst _ (he 3 (by decide)) (by omega)
    omega

def kind (p k i : ℕ) : Fin 3 := if i < p*k then 0 else if i < p*k+2*k then 1 else 2

def total (p k : ℕ) := p*k+2*k+k

theorem kind_sum (p k : ℕ) (f : Fin 3 → ℕ) :
    ∑ i ∈ range (total p k), f (kind p k i) = p*k*f 0 + 2*k*f 1 + k*f 2 := by
  have csum (n t : ℕ) (g : ℕ → ℕ) (hc : ∀ i ∈ range n, g i = t) : (∑ i ∈ range n, g i) = n*t := by
    simpa only [card_range] using (sum_const_nat hc)
  rw [total,sum_range_add,sum_range_add]
  have h₀ : (∑ i ∈ range (p*k), f (kind p k i)) = p*k*f 0 := by
    apply csum
    intro i hi
    rw [kind,if_pos (mem_range.mp hi)]
  have h₁ : (∑ i ∈ range (2*k), f (kind p k (p*k+i))) = 2*k*f 1 := by
    apply csum
    intro i hi
    have := mem_range.mp hi
    rw [kind,if_neg (by omega),if_pos (by omega)]
  have h₂ : (∑ i ∈ range k, f (kind p k (p*k+2*k+i))) = k*f 2 := by
    apply csum
    intro i _
    rw [kind,if_neg (by omega),if_neg (by omega)]
  rw [h₀,h₁,h₂]

def exampleSet (b : Bool) (p k : ℕ) := assemble b (total p k) (kind p k)

theorem examples (p k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    C (exampleSet false p k) = C (exampleSet true p k) ∧
    ¬ Congruent (exampleSet false p k) (exampleSet true p k) ∧
    (∀ b, (exampleSet b p k).card = (3*p+14)*k) ∧
    ∀ b x, x ∈ exampleSet b p k → 0 ≤ x ∧ x ≤ 840*(total p k : ℤ)^9 + 13 := by
  have hpk := Nat.mul_pos hp hk
  refine ⟨homometric _ _,inequivalent _ _ (by unfold total; omega) ?_ ?_,?_,fun b => coordinate_bound b _ _⟩
  · rw [kind,if_pos hpk]
  · unfold total kind
    rw [if_neg (by omega),if_neg (by omega)]
  · intro b
    rw [exampleSet,assemble_card,kind_sum p k (fun i => (low b i).card)]
    simp [card_low]
    ring

end PhaseRecovery.Blocks
#print axioms PhaseRecovery.Blocks.examples

