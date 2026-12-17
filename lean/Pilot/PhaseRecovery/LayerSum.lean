import Pilot.PhaseRecovery.Layers

open Finset
namespace PhaseRecovery.Switch
variable (s : ℕ) [NeZero s]

theorem sum_X (hs : 2 ≤ s) (f : Ambient s → ℕ) :
    (∑ x ∈ X s, f x) = (∑ i ∈ indices s, f (posPt s i)) +
      (∑ i ∈ indices s, f (negPt s i)) + ∑ a : ZMod s, f (label s (s^2),a) := by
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
  rw [X,points,sum_union (off_fiber (core_avoid hs)),corePts,sum_union hd,sum_image hp,sum_image hn,
    fiber,sum_product,sum_singleton]
  rfl

theorem expand_step (hs : 2 ≤ s) (p n t : ℕ) (f : Ambient s → ℕ) :
    (∑ x ∈ X s, layer s p n t (fun y => f (x+y))) =
      layer s (p+1) n t f + layer s p (n+1) t f + layer s p n (t+1) f := by
  rw [sum_X s hs,layer_pos,layer_neg,layer_fiber]

theorem expand_one (hs : 2 ≤ s) (f : Ambient s → ℕ) :
    (∑ x ∈ X s, f x) = layer s 1 0 0 f + layer s 0 1 0 f + layer s 0 0 1 f := by
  simpa only [layer_zero,add_zero] using expand_step s hs 0 0 0 f

theorem expand_pair (hs : 2 ≤ s) (f : Ambient s → ℕ) :
    (∑ x ∈ X s, ∑ y ∈ X s, f (x+y)) =
      layer s 2 0 0 f + layer s 0 2 0 f + layer s 0 0 2 f +
      2 * (layer s 1 1 0 f + layer s 1 0 1 f + layer s 0 1 1 f) := by
  have hh (x : Ambient s) := expand_one s hs (fun y => f (x+y))
  simp only [hh,sum_add_distrib]
  rw [expand_step s hs 1 0 0 f,expand_step s hs 0 1 0 f,expand_step s hs 0 0 1 f]
  ring

theorem expand_triple (hs : 2 ≤ s) (f : Ambient s → ℕ) :
    (∑ x ∈ X s, ∑ y ∈ X s, ∑ z ∈ X s, f (x+y+z)) =
      layer s 3 0 0 f + layer s 0 3 0 f + layer s 0 0 3 f +
      3 * (layer s 2 1 0 f + layer s 1 2 0 f + layer s 2 0 1 f +
        layer s 0 2 1 f + layer s 1 0 2 f + layer s 0 1 2 f) + 6 * layer s 1 1 1 f := by
  have hh (x : Ambient s) := expand_pair s hs (fun y => f (x+y))
  simp only [add_assoc,hh,sum_add_distrib,← mul_sum]
  rw [expand_step s hs 2 0 0 f,expand_step s hs 0 2 0 f,expand_step s hs 0 0 2 f,
    expand_step s hs 1 1 0 f,expand_step s hs 1 0 1 f,expand_step s hs 0 1 1 f]
  ring

theorem expand_triples (hs : 2 ≤ s) (f : Ambient s → ℕ) :
    (∑ p ∈ triples (X s), f (ts p)) =
      layer s 3 0 0 f + layer s 0 3 0 f + layer s 0 0 3 f +
      3 * (layer s 2 1 0 f + layer s 1 2 0 f + layer s 2 0 1 f +
        layer s 0 2 1 f + layer s 1 0 2 f + layer s 0 1 2 f) + 6 * layer s 1 1 1 f := by
  simp only [triples,sum_product,ts]
  exact expand_triple s hs f

def freq (p n t : ℕ) (z : Ambient s) := layer s p n t (fun y => if y=z then 1 else 0)

theorem freq_zero (hs : 2 ≤ s) {p n t r m l : ℕ}
    (hn : p+n+t ≤ 3) (hl : p+n+t = r+m+l) (hd : (p,n,t) ≠ (r,m,l))
    {u v : List ℕ} {w : List (ZMod s)} (hu : u ∈ words (indices s) p)
    (hv : v ∈ words (indices s) n) (hw : w ∈ words (univ : Finset (ZMod s)) t) :
    freq s r m l (value s u v w) = 0 := by
  unfold freq layer
  refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => sum_eq_zero fun c hc => if_neg ?_
  intro he
  have lu := (words_iff.mp hu).1
  have lv := (words_iff.mp hv).1
  have lw := (words_iff.mp hw).1
  have la := (words_iff.mp ha).1
  have lb := (words_iff.mp hb).1
  have lc := (words_iff.mp hc).1
  have hh := label_balance hs (word_indices hu) (word_indices hv) (word_indices ha)
    (word_indices hb) (by rw [lu,lv,lw,la,lb,lc,hl]) (by rwa [lu,lv,lw]) (congrArg Prod.fst he.symm)
  apply hd
  rw [← lu,← lv,← lw,← la,← lb,← lc,hh.1,hh.2.1,hh.2.2.1]

end PhaseRecovery.Switch
#print axioms PhaseRecovery.Switch.expand_triples
#print axioms PhaseRecovery.Switch.freq_zero
