import Pilot.PhaseRecovery.LayerEnergy

open Finset
open scoped Classical
namespace PhaseRecovery.Switch

variable (s : ℕ)

theorem value_match (hs : 2 ≤ s) {p n t : ℕ} (hn : p+n+t ≤ 3)
    {u v a b : List ℕ} {w c : List (ZMod s)}
    (hu : u ∈ words (indices s) p) (hv : v ∈ words (indices s) n) (hw : w.length = t)
    (ha : a ∈ words (indices s) p) (hb : b ∈ words (indices s) n) (hc : c.length = t) :
    value s a b c = value s u v w ↔
      (u ++ b).Perm (a ++ v) ∧ residue s b + c.sum = residue s v + w.sum := by
  have lu := (words_iff.mp hu).1
  have lv := (words_iff.mp hv).1
  have la := (words_iff.mp ha).1
  have lb := (words_iff.mp hb).1
  constructor
  · intro e
    have h := label_balance hs (word_indices hu) (word_indices hv) (word_indices ha)
      (word_indices hb) (by rw [lu,lv,la,lb,hw,hc]) (by rwa [lu,lv,hw]) (congrArg Prod.fst e.symm)
    exact ⟨h.2.2.2,congrArg Prod.snd e⟩
  · rintro ⟨hp,hc'⟩
    have h := (hp.map (label s)).sum_eq
    simp only [List.map_append,List.sum_append] at h
    change labelSum s u + labelSum s b = labelSum s a + labelSum s v at h
    refine Prod.ext ?_ hc'
    simp only [value,hw,hc]
    apply congrArg (· + labelSum s (List.replicate t (s^2)))
    calc
      _ = (labelSum s a + labelSum s v) - labelSum s b - labelSum s v := by abel
      _ = _ := by rw [← h]; abel

def baseMass (p n : ℕ) (R : List ℕ → List ℕ → Prop) [DecidableRel R] : ℕ := by

  exact ∑ u ∈ words (indices s) p, ∑ v ∈ words (indices s) n,
    ∑ a ∈ words (indices s) p, ∑ b ∈ words (indices s) n,
      if (u++b).Perm (a++v) ∧ R b v then 1 else 0

def plain (p n : ℕ) := baseMass s p n (fun _ _ => True)
def fixed (p n : ℕ) := baseMass s p n (fun b v => residue s b = residue s v)

theorem plain_symm (p n : ℕ) : plain s p n = plain s n p := by
  unfold plain baseMass
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  have flip {x y z w : List ℕ} (h : (x++y).Perm (z++w)) : (w++z).Perm (y++x) :=
    List.perm_append_comm.trans (h.symm.trans List.perm_append_comm)
  exact if_congr (and_congr ⟨flip,flip⟩ Iff.rfl) rfl rfl

theorem residue_map (l : List ℕ) : residue s l = (l.map (fun i : ℕ => (i : ZMod s))).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have he : residue s (a::l) = (a : ZMod s) + residue s l := List.sum_cons
    rw [he,ih,List.map_cons,List.sum_cons]

theorem fixed_symm (p n : ℕ) : fixed s p n = fixed s n p := by
  unfold fixed baseMass
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  have flip {x y z w : List ℕ} (h : (x++y).Perm (z++w) ∧ residue s y = residue s w) :
      (w++z).Perm (y++x) ∧ residue s z = residue s x := by
    have e := (h.1.map (fun i : ℕ => (i : ZMod s))).sum_eq
    simp only [List.map_append,List.sum_append] at e
    rw [← residue_map, ← residue_map, ← residue_map, ← residue_map] at e
    rw [h.2] at e
    exact ⟨List.perm_append_comm.trans (h.1.symm.trans List.perm_append_comm),
      (add_right_cancel e).symm⟩
  exact if_congr ⟨flip,flip⟩ rfl rfl

theorem fixed_pos (p : ℕ) : fixed s p 0 = plain s p 0 := by
  simp only [fixed,plain,baseMass,words,sum_singleton,eq_self_iff_true]

variable [NeZero s]

theorem no_fiber (hs : 2 ≤ s) (p n : ℕ) (hn : p+n ≤ 3) :
    selfMass s p n 0 = fixed s p n := by
  simp only [selfMass,layer,freq,words,sum_singleton,fixed,baseMass]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv =>
    sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  apply if_congr _ rfl rfl
  simpa only [List.sum_nil,add_zero] using
    value_match s hs (t := 0) (w := []) (c := []) hn hu hv rfl ha hb rfl

theorem fiber_choices (k : ℕ) (x y : ZMod s) :
    (∑ c ∈ words (univ : Finset (ZMod s)) (k+1), if x+c.sum = y then 1 else (0:ℕ)) = s^k := by
  rw [sum_words_succ,sum_comm]
  have h (l : List (ZMod s)) (a : ZMod s) : x+(a::l).sum = y ↔ a = y-x-l.sum := by
    rw [List.sum_cons,eq_sub_iff_add_eq,eq_sub_iff_add_eq,add_comm (a+l.sum)]
  simp only [h,sum_ite_eq',mem_univ,if_true,← card_eq_sum_ones,card_words,card_univ,ZMod.card]

theorem fiber_frequency (hs : 2 ≤ s) {p n k : ℕ} (hn : p+n+(k+1) ≤ 3)
    {u v : List ℕ} {w : List (ZMod s)} (hu : u ∈ words (indices s) p)
    (hv : v ∈ words (indices s) n) (hw : w.length = k+1) :
    freq s p n (k+1) (value s u v w) =
      s^k * ∑ a ∈ words (indices s) p, ∑ b ∈ words (indices s) n,
        if (u++b).Perm (a++v) ∧ True then 1 else 0 := by
  unfold freq layer
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  let W := words (univ : Finset (ZMod s)) (k+1)
  have e : (∑ c ∈ W, if value s a b c = value s u v w then 1 else (0:ℕ)) =
      ∑ c ∈ W, if (u++b).Perm (a++v) ∧ residue s b + c.sum = residue s v + w.sum then 1 else 0 := by
    refine sum_congr rfl fun c hc => ?_
    exact if_congr (value_match s hs hn hu hv hw ha hb (words_iff.mp hc).1) rfl rfl
  rw [e]
  by_cases h : (u++b).Perm (a++v)
  · simp only [h,true_and,if_true,mul_one]
    exact fiber_choices s k _ _
  · simp [h]

theorem with_fiber (hs : 2 ≤ s) (p n k : ℕ) (hn : p+n+(k+1) ≤ 3) :
    selfMass s p n (k+1) = s^(k+1) * s^k * plain s p n := by
  unfold selfMass layer plain baseMass
  rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [sum_congr rfl (fun w hw => fiber_frequency s hs hn hu hv (words_iff.mp hw).1)]
  rw [sum_const,Nat.nsmul_eq_mul,card_words,card_univ,ZMod.card,mul_assoc]

end PhaseRecovery.Switch
#print axioms PhaseRecovery.Switch.with_fiber
#print axioms PhaseRecovery.Switch.no_fiber


