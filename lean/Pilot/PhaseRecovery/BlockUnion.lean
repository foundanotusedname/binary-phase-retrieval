import Pilot.PhaseRecovery.BlockTables
import Pilot.PhaseRecovery.IntegerLabels

open Finset
namespace PhaseRecovery.Blocks

def offset (r i : ℕ) := 40*(Direct.mark r i : ℤ)

def tile (b : Bool) (r : ℕ) (τ : ℕ → Fin 3) (i : ℕ) :=
  (low b (τ i)).image fun x => offset r i+x

def assemble (b : Bool) (r : ℕ) (τ : ℕ → Fin 3) := (range r).biUnion (tile b r τ)

theorem gap (r : ℕ) {i j : ℕ} (h : i < j) : offset r i+40 ≤ offset r j := by
  have := Direct.mark_strict r h
  unfold offset
  omega

theorem tile_bounds {b : Bool} {r i : ℕ} {τ : ℕ → Fin 3} {x : ℤ} (hx : x ∈ tile b r τ i) :
    offset r i ≤ x ∧ x ≤ offset r i+13 := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have := range_low _ _ _ hy
  omega

theorem disjoint_tiles (b : Bool) (r : ℕ) (τ : ℕ → Fin 3) :
    (↑(range r) : Set ℕ).PairwiseDisjoint (tile b r τ) := by
  intro i _ j _ h
  apply disjoint_left.mpr
  intro x hx hy
  have h₁ := tile_bounds hx
  have h₂ := tile_bounds hy
  rcases lt_or_gt_of_ne h with h|h
  · have := gap r h
    omega
  · have := gap r h
    omega

theorem assemble_card (b : Bool) (r : ℕ) (τ : ℕ → Fin 3) :
    (assemble b r τ).card = ∑ i ∈ range r, (low b (τ i)).card := by
  rw [assemble,card_biUnion (disjoint_tiles _ _ _)]
  exact sum_congr rfl fun i _ => card_image_of_injective _ (add_right_injective _)

theorem mixed_tile (b : Bool) (r : ℕ) (τ : ℕ → Fin 3) (i j : ℕ) (d : ℤ) :
    mixed (tile b r τ i) (tile b r τ j) d =
      mixed (low b (τ i)) (low b (τ j)) (d+offset r i-offset r j) := by
  unfold mixed tile
  rw [card_filter,card_filter,sum_image (add_right_injective _).injOn]
  refine sum_congr rfl fun x _ => ?_
  have h : offset r i+x+d ∈ (low b (τ j)).image (fun y => offset r j+y) ↔
      x+(d+offset r i-offset r j) ∈ low b (τ j) := by
    constructor
    · intro hx
      obtain ⟨y,hy,he⟩ := mem_image.mp hx
      rwa [show x+(d+offset r i-offset r j)=y by omega]
    · intro hx
      exact mem_image.mpr ⟨_,hx,by omega⟩
  simp only [h]

theorem split_rows (b : Bool) (r : ℕ) (τ : ℕ → Fin 3) (d : ℤ) :
    C (assemble b r τ) d = ∑ i ∈ range r, ∑ j ∈ range r, mixed (tile b r τ i) (tile b r τ j) d := by
  change mixed (assemble b r τ) (assemble b r τ) d = _
  simp only [← mixed_edges,card_filter,sum_product]
  unfold assemble
  rw [sum_biUnion (disjoint_tiles b r τ)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := range r) (t := tile b r τ i)]
  exact sum_congr rfl fun a _ => sum_biUnion (disjoint_tiles _ _ _)

theorem homometric (r : ℕ) (τ : ℕ → Fin 3) :
    C (assemble false r τ) = C (assemble true r τ) := by
  funext d
  simp only [split_rows,mixed_tile,cross_table]

theorem coordinate_bound (b : Bool) (r : ℕ) (τ : ℕ → Fin 3) (x : ℤ)
    (hx : x ∈ assemble b r τ) : 0 ≤ x ∧ x ≤ 840*(r:ℤ)^9+13 := by
  obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hx
  have hb := tile_bounds hm
  have h := Direct.label_bound r (Direct.mark r i) (mem_image_of_mem _ hi)
  unfold offset at hb
  omega

end PhaseRecovery.Blocks
#print axioms PhaseRecovery.Blocks.homometric
#print axioms PhaseRecovery.Blocks.coordinate_bound
