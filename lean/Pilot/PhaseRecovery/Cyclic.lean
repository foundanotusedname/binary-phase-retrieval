import Pilot.PhaseRecovery.Switch
import Pilot.PhaseRecovery.Labels
import Pilot.PhaseRecovery.EncodingTransfer

open Finset
namespace PhaseRecovery.Switch

abbrev Ambient (s : ℕ) := ZMod (modulus s) × ZMod s

def posPt (s i : ℕ) : Ambient s := (label s i,0)
def negPt (s i : ℕ) : Ambient s := (-label s i,(i : ZMod s))

def corePts (s : ℕ) := (range (s^2)).image (posPt s) ∪ (range (s^2)).image (negPt s)

theorem core_cases {s : ℕ} {x : Ambient s} : x ∈ corePts s ↔
    (∃ i < s^2, posPt s i = x) ∨ (∃ i < s^2, negPt s i = x) := by
  simp only [corePts,mem_union,mem_image,mem_range]

theorem core_inj {s : ℕ} (hs : 2 ≤ s) : Set.InjOn Prod.fst (corePts s : Set (Ambient s)) := by
  intro x hx y hy he
  rcases core_cases.mp hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ <;>
    rcases core_cases.mp hy with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · exact congrArg (posPt s) (label_inj hs hi.le hj.le he)
  · exact (opposite_ne hs hi.le hj.le he).elim
  · exact (opposite_ne hs hj.le hi.le he.symm).elim
  · exact congrArg (negPt s) (label_inj hs hi.le hj.le (neg_injective he))

theorem card_core {s : ℕ} (hs : 2 ≤ s) : (corePts s).card = 2*s^2 := by
  have hp : Set.InjOn (posPt s) ↑(range (s^2)) := by
    intro i hi j hj h
    exact label_inj hs (mem_range.mp hi).le (mem_range.mp hj).le (congrArg Prod.fst h)
  have hn : Set.InjOn (negPt s) ↑(range (s^2)) := by
    intro i hi j hj h
    exact label_inj hs (mem_range.mp hi).le (mem_range.mp hj).le (neg_injective (congrArg Prod.fst h))
  have hd : Disjoint ((range (s^2)).image (posPt s)) ((range (s^2)).image (negPt s)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,h⟩ := mem_image.mp hy
    exact opposite_ne hs (mem_range.mp hi).le (mem_range.mp hj).le (congrArg Prod.fst h.symm)
  rw [corePts,card_union_of_disjoint hd,card_image_of_injOn hp,card_image_of_injOn hn,card_range,two_mul]

theorem core_symm (s : ℕ) (x : Ambient s) (hx : x ∈ corePts s) :
    ∃ y ∈ corePts s, y.1 = -x.1 := by
  rcases core_cases.mp hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · exact ⟨_,core_cases.mpr (.inr ⟨i,hi,rfl⟩),rfl⟩
  · exact ⟨_,core_cases.mpr (.inl ⟨i,hi,rfl⟩),by simp [negPt,posPt]⟩

theorem core_avoid {s : ℕ} (hs : 2 ≤ s) (x : Ambient s) (hx : x ∈ corePts s) :
    x.1 ≠ label s (s^2) := by
  rcases core_cases.mp hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · exact fun h => hi.ne (label_inj hs hi.le le_rfl h)
  · exact fun h => opposite_ne hs le_rfl hi.le h.symm

theorem core_avoid_neg {s : ℕ} (hs : 2 ≤ s) (x : Ambient s) (hx : x ∈ corePts s) :
    x.1 ≠ -label s (s^2) := by
  obtain ⟨y,hy,he⟩ := core_symm s x hx
  exact fun h => core_avoid hs y hy (by rw [he,h,neg_neg])

variable (s : ℕ) [NeZero s]

def X := points (corePts s) (label s (s^2))
def Y := points (corePts s) (-label s (s^2))

theorem card_X (hs : 2 ≤ s) : (X s).card = 2*s^2+s := by
  rw [X,card_points _ _ (core_avoid hs),card_core hs,ZMod.card]

theorem same_table (hs : 2 ≤ s) : C (X s) = C (Y s) :=
  switch_table _ _ (core_avoid hs) (core_avoid_neg hs) (mass_even _ (core_inj hs) (core_symm s))

theorem different (hs : 2 ≤ s) : ¬ Congruent (Y s) (X s) := by
  have ht : (1 : ZMod s) ≠ 0 := by
    intro h
    have he : ((1 : ℕ) : ZMod s) = ((0 : ℕ) : ZMod s) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (by omega : 1 < s),Nat.zero_mod] at he
    omega
  have h₀ : 0 < s^2 := by nlinarith
  have h₁ : 1 < s^2 := by nlinarith
  apply switch_inequivalent _ _ 1 ht (core_inj hs) (core_avoid hs)
    (posPt s 0) (posPt s 1) (negPt s 0) (negPt s 1)
    (core_cases.mpr (.inl ⟨0,h₀,rfl⟩)) (core_cases.mpr (.inl ⟨1,h₁,rfl⟩))
    (core_cases.mpr (.inr ⟨0,h₀,rfl⟩)) (core_cases.mpr (.inr ⟨1,h₁,rfl⟩)) rfl rfl
  · simpa [posPt,negPt] using Ne.symm ht
  · intro z hz
    rcases core_cases.mp hz with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact miss_pos hs hi
    · exact miss_neg hs hi

omit [NeZero s] in
def crtMap : Ambient s →+ ZMod (modulus s*s) :=
  (ZMod.chineseRemainder (modulus_coprime s)).symm.toRingHom.toAddMonoidHom

omit [NeZero s] in
theorem crt_injective : Function.Injective (crtMap s) :=
  (ZMod.chineseRemainder (modulus_coprime s)).symm.injective

def cyclicX := (X s).image (crtMap s)
def cyclicY := (Y s).image (crtMap s)

theorem cyclic_switch (hs : 2 ≤ s) :
    (cyclicX s).card = 2*s^2+s ∧ C (cyclicX s) = C (cyclicY s) ∧
    ¬ Congruent (cyclicY s) (cyclicX s) ∧ E (cyclicX s) = E (X s) ∧ M (cyclicX s) = M (X s) := by
  have hinj := (crt_injective s).injOn (s := Encoding.sums (X s ∪ Y s))
  have hx : X s ⊆ X s ∪ Y s := subset_union_left
  have hy : Y s ⊆ X s ∪ Y s := subset_union_right
  exact ⟨(card_image_of_injective _ (crt_injective s)).trans (card_X s hs),
    (Encoding.map_C_iff hinj hx hy).mpr (same_table s hs),
    fun h => different s hs ((Encoding.map_congruent_iff hinj hy hx).mp h),
    Encoding.map_E hinj hx,Encoding.map_M hinj hx⟩

end PhaseRecovery.Switch
#print axioms PhaseRecovery.Switch.cyclic_switch
