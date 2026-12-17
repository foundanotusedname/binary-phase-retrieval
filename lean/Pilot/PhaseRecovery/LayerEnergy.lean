import Pilot.PhaseRecovery.LayerSum

open Finset
namespace PhaseRecovery.Switch
variable (s : ℕ) [NeZero s]

def selfMass (p n t : ℕ) := layer s p n t (freq s p n t)

theorem layer_add (p n t : ℕ) (f g : Ambient s → ℕ) :
    layer s p n t (fun x => f x + g x) = layer s p n t f + layer s p n t g := by
  simp only [layer,sum_add_distrib]

theorem layer_mul (p n t m : ℕ) (f : Ambient s → ℕ) :
    layer s p n t (fun x => m * f x) = m * layer s p n t f := by
  simp only [layer,mul_sum]

theorem layer_const (p n t k : ℕ) :
    layer s p n t (fun _ => k) = (s^2)^p * ((s^2)^n * (s^t*k)) := by
  simp only [layer,sum_const,Nat.nsmul_eq_mul,card_words,indices,card_range,card_univ,ZMod.card]

theorem layer_pairing (hs : 2 ≤ s) (p n t r m l : ℕ) (hn : p+n+t ≤ 3)
    (hl : p+n+t = r+m+l) :
    layer s p n t (freq s r m l) = if (p,n,t) = (r,m,l) then selfMass s p n t else 0 := by
  split
  · rename_i he
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    rfl
  · rename_i hd
    unfold layer
    exact sum_eq_zero fun u hu => sum_eq_zero fun v hv => sum_eq_zero fun w hw =>
      freq_zero s hs hn hl hd hu hv hw

def pairMass (A : Finset (Ambient s)) :=
  ∑ x ∈ A, ∑ y ∈ A, ∑ a ∈ A, ∑ b ∈ A, if a+b = x+y then 1 else (0:ℕ)

theorem pair_decomposition (hs : 2 ≤ s) :
    pairMass s (X s) = selfMass s 2 0 0 + selfMass s 0 2 0 + selfMass s 0 0 2 +
    4 * (selfMass s 1 1 0 + selfMass s 1 0 1 + selfMass s 0 1 1) := by
  let F := fun z : Ambient s => ∑ a ∈ X s, ∑ b ∈ X s, if a+b=z then 1 else (0:ℕ)
  have hF (z : Ambient s) : F z = freq s 2 0 0 z + freq s 0 2 0 z + freq s 0 0 2 z +
      2*(freq s 1 1 0 z + freq s 1 0 1 z + freq s 0 1 1 z) :=
    expand_pair s hs (fun y => if y=z then 1 else 0)
  change (∑ x ∈ X s, ∑ y ∈ X s, F (x+y)) = _
  rw [expand_pair s hs F]
  have h (p n t : ℕ) (hn : p+n+t=2) : layer s p n t F =
      (if (p,n,t)=(2,0,0) then selfMass s p n t else 0) +
      (if (p,n,t)=(0,2,0) then selfMass s p n t else 0) +
      (if (p,n,t)=(0,0,2) then selfMass s p n t else 0) +
      2*((if (p,n,t)=(1,1,0) then selfMass s p n t else 0) +
        (if (p,n,t)=(1,0,1) then selfMass s p n t else 0) +
        (if (p,n,t)=(0,1,1) then selfMass s p n t else 0)) := by
    rw [funext hF]
    simp only [layer_add,layer_mul]
    have hp := layer_pairing s hs p n t
    have hle : p+n+t ≤ 3 := by omega
    rw [hp 2 0 0 hle hn,hp 0 2 0 hle hn,hp 0 0 2 hle hn,hp 1 1 0 hle hn,
      hp 1 0 1 hle hn,hp 0 1 1 hle hn]
  rw [h 2 0 0 rfl,h 0 2 0 rfl,h 0 0 2 rfl,h 1 1 0 rfl,h 1 0 1 rfl,h 0 1 1 rfl]
  simp only [Prod.mk.injEq,reduceCtorEq, and_self, and_true, true_and, false_and, and_false,
    if_true,if_false,zero_add,add_zero,mul_zero]
  norm_num
  ring

def fullFreq (z : Ambient s) := ∑ a ∈ triples (X s), if ts a=z then 1 else (0:ℕ)

theorem energy_as_sum : tripleEnergy (X s) = ∑ a ∈ triples (X s), fullFreq s (ts a) := by
  rw [tripleEnergy,card_filter,sum_product]
  unfold fullFreq
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by simp only [eq_comm]

theorem fullFreq_expand (hs : 2 ≤ s) (z : Ambient s) :
    fullFreq s z = freq s 3 0 0 z + freq s 0 3 0 z + freq s 0 0 3 z +
      3 * (freq s 2 1 0 z + freq s 1 2 0 z + freq s 2 0 1 z +
        freq s 0 2 1 z + freq s 1 0 2 z + freq s 0 1 2 z) + 6 * freq s 1 1 1 z :=
  expand_triples s hs (fun y => if y=z then 1 else 0)

def term (p n t r m l : ℕ) := if (p,n,t)=(r,m,l) then selfMass s p n t else 0

theorem full_layer (hs : 2 ≤ s) (p n t : ℕ) (hn : p+n+t=3) :
    layer s p n t (fullFreq s) =
      term s p n t 3 0 0 + term s p n t 0 3 0 + term s p n t 0 0 3 +
      3 * (term s p n t 2 1 0 + term s p n t 1 2 0 + term s p n t 2 0 1 +
        term s p n t 0 2 1 + term s p n t 1 0 2 + term s p n t 0 1 2) + 6 * term s p n t 1 1 1 := by
  rw [funext (fullFreq_expand s hs)]
  simp only [layer_add,layer_mul,term]
  have hp := layer_pairing s hs p n t
  rw [hp 3 0 0 hn.le hn,hp 0 3 0 hn.le hn,hp 0 0 3 hn.le hn,hp 2 1 0 hn.le hn,
    hp 1 2 0 hn.le hn,hp 2 0 1 hn.le hn,hp 0 2 1 hn.le hn,hp 1 0 2 hn.le hn,
    hp 0 1 2 hn.le hn,hp 1 1 1 hn.le hn]

set_option maxHeartbeats 800000 in
theorem triple_decomposition (hs : 2 ≤ s) :
    tripleEnergy (X s) = selfMass s 3 0 0 + selfMass s 0 3 0 + selfMass s 0 0 3 +
      9 * (selfMass s 2 1 0 + selfMass s 1 2 0 + selfMass s 2 0 1 +
        selfMass s 0 2 1 + selfMass s 1 0 2 + selfMass s 0 1 2) + 36 * selfMass s 1 1 1 := by
  rw [energy_as_sum,expand_triples s hs]
  have h := full_layer s hs
  rw [h 3 0 0 rfl,h 0 3 0 rfl,h 0 0 3 rfl,h 2 1 0 rfl,h 1 2 0 rfl,h 2 0 1 rfl,
    h 0 2 1 rfl,h 1 0 2 rfl,h 0 1 2 rfl,h 1 1 1 rfl]
  simp only [term,Prod.mk.injEq]
  norm_num
  <;> ring

end PhaseRecovery.Switch
#print axioms PhaseRecovery.Switch.pair_decomposition
#print axioms PhaseRecovery.Switch.triple_decomposition

