import Pilot.PhaseRecovery.Cyclic
import Pilot.PhaseRecovery.Newton
import Mathlib.Data.List.Count

open Finset
namespace PhaseRecovery.Switch

variable {α : Type*} [DecidableEq α]

def words (A : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | k+1 => (A ×ˢ words A k).image fun x => x.1 :: x.2

theorem words_iff {A : Finset α} {l : List α} {k : ℕ} :
    l ∈ words A k ↔ l.length = k ∧ ∀ a ∈ l, a ∈ A := by
  induction k generalizing l with
  | zero => simp [words]; exact fun h => by subst l; simp
  | succ k ih =>
    cases l with
    | nil => simp [words]
    | cons x l =>
      simp only [words,mem_image,Prod.exists,mem_product,List.cons.injEq,List.length_cons,
        Nat.succ.injEq,List.forall_mem_cons,ih]
      constructor
      · rintro ⟨a,u,⟨ha,hu⟩,rfl,rfl⟩
        exact ⟨hu.1,ha,hu.2⟩
      · rintro ⟨hl,hx,h⟩
        exact ⟨x,l,⟨hx,hl,h⟩,rfl,rfl⟩

theorem sum_words_succ (A : Finset α) (k : ℕ) (f : List α → ℕ) :
    (∑ l ∈ words A (k+1), f l) = ∑ x ∈ A, ∑ l ∈ words A k, f (x::l) := by
  rw [words,sum_image,sum_product]
  rintro ⟨x,l⟩ _ ⟨y,m⟩ _ e
  exact Prod.ext (List.cons.inj e).1 (List.cons.inj e).2

theorem card_words (A : Finset α) (k : ℕ) : (words A k).card = A.card^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [card_eq_sum_ones,sum_words_succ]
    simp only [← card_eq_sum_ones,ih,sum_const,Nat.nsmul_eq_mul,pow_succ',Nat.cast_id,mul_one]

def indices (s : ℕ) := range (s^2)

def labelSum (s : ℕ) (u : List ℕ) := (u.map (label s)).sum

def residue (s : ℕ) (u : List ℕ) : ZMod s := (u.map (fun i => (i : ZMod s))).sum

def value (s : ℕ) (u v : List ℕ) (w : List (ZMod s)) : Ambient s :=
  (labelSum s u - labelSum s v + labelSum s (List.replicate w.length (s^2)), residue s v + w.sum)

theorem val_pos (s i : ℕ) (u v : List ℕ) (w : List (ZMod s)) :
    value s (i::u) v w = posPt s i + value s u v w := by
  apply Prod.ext
  · simp only [value,labelSum,List.map_cons,List.sum_cons,posPt,Prod.fst_add]; abel
  · simp [value,posPt]

theorem val_neg (s i : ℕ) (u v : List ℕ) (w : List (ZMod s)) :
    value s u (i::v) w = negPt s i + value s u v w := by
  apply Prod.ext
  · simp only [value,labelSum,List.map_cons,List.sum_cons,negPt,Prod.fst_add]; abel
  · change residue s (i::v) + w.sum = (i : ZMod s) + (residue s v + w.sum)
    have hh : residue s (i::v) = (i : ZMod s) + residue s v := List.sum_cons
    rw [hh,add_assoc]

theorem val_fiber (s : ℕ) (a : ZMod s) (u v : List ℕ) (w : List (ZMod s)) :
    value s u v (a::w) = (label s (s^2),a) + value s u v w := by
  apply Prod.ext
  · simp only [value,labelSum,List.length_cons,List.replicate_succ,List.map_cons,List.sum_cons,
      Prod.fst_add]; abel
  · simp only [value,List.sum_cons,Prod.snd_add]; abel

theorem word_indices {s k : ℕ} {u : List ℕ} (hu : u ∈ words (indices s) k) :
    ∀ i ∈ u, i < s^2 := fun i hi => mem_range.mp ((words_iff.mp hu).2 i hi)

theorem label_balance {s : ℕ} (hs : 2 ≤ s) {u v a b : List ℕ} {w c : List (ZMod s)}
    (hu : ∀ i ∈ u, i < s^2) (hv : ∀ i ∈ v, i < s^2)
    (ha : ∀ i ∈ a, i < s^2) (hb : ∀ i ∈ b, i < s^2)
    (hl : u.length + v.length + w.length = a.length + b.length + c.length)
    (hn : u.length + v.length + w.length ≤ 3)
    (he : (value s u v w).1 = (value s a b c).1) :
    u.length = a.length ∧ v.length = b.length ∧ w.length = c.length ∧
      (u ++ b).Perm (a ++ v) := by
  let cap (n : ℕ) := List.replicate n (s^2)
  have good (l r : List ℕ) (n : ℕ) (hl' : ∀ i ∈ l, i < s^2) (hr : ∀ i ∈ r, i < s^2) :
      ∀ i ∈ (l ++ r) ++ cap n, i ≤ s^2 := by
    intro i hi
    rcases List.mem_append.mp hi with h|h
    · rcases List.mem_append.mp h with h|h
      · exact (hl' _ h).le
      · exact (hr _ h).le
    · exact (List.mem_replicate.mp h).2.le
  have hperm : ((u ++ b) ++ cap w.length).Perm ((a ++ v) ++ cap c.length) := by
    refine six_cancel hs _ _ (good _ _ _ hu hb) (good _ _ _ ha hv) ?_ ?_
    · simp only [cap,List.length_append,List.length_replicate]
      omega
    · simp only [List.map_append,List.sum_append]
      change labelSum s u + labelSum s b + labelSum s (cap w.length) =
        labelSum s a + labelSum s v + labelSum s (cap c.length)
      change labelSum s u - labelSum s v + labelSum s (cap w.length) =
        labelSum s a - labelSum s b + labelSum s (cap c.length) at he
      calc
        _ = (labelSum s u - labelSum s v + labelSum s (cap w.length)) + labelSum s b + labelSum s v := by abel
        _ = _ := by rw [he]; abel
  have count_zero (l : List ℕ) (h : ∀ i ∈ l, i < s^2) : l.count (s^2) = 0 :=
    List.count_eq_zero_of_not_mem fun hx => (Nat.lt_irrefl _) (h _ hx)
  have hlen := hperm.length_eq
  have hw := (List.perm_iff_count.mp hperm) (s^2)
  simp only [List.count_append,count_zero u hu,count_zero v hv,count_zero a ha,count_zero b hb,
    cap,List.count_replicate,beq_self_eq_true,if_true,zero_add] at hw
  have hc : w.length = c.length := by simpa using hw
  simp only [cap,List.length_append,List.length_replicate] at hlen
  refine ⟨by omega,by omega,hc,?_⟩
  rw [hc] at hperm
  exact (List.perm_append_right_iff _).mp hperm

variable (s : ℕ) [NeZero s]

def layer (p n t : ℕ) (f : Ambient s → ℕ) :=
  ∑ u ∈ words (indices s) p, ∑ v ∈ words (indices s) n,
    ∑ w ∈ words (univ : Finset (ZMod s)) t, f (value s u v w)

theorem layer_zero (f : Ambient s → ℕ) : layer s 0 0 0 f = f 0 := by
  simp [layer,words,value,labelSum,residue] <;> rfl

theorem layer_pos (p n t : ℕ) (f : Ambient s → ℕ) :
    layer s (p+1) n t f = ∑ i ∈ indices s, layer s p n t (fun x => f (posPt s i + x)) := by
  unfold layer
  rw [sum_words_succ]
  simp only [val_pos]

theorem layer_neg (p n t : ℕ) (f : Ambient s → ℕ) :
    layer s p (n+1) t f = ∑ i ∈ indices s, layer s p n t (fun x => f (negPt s i + x)) := by
  unfold layer
  simp only [sum_words_succ,val_neg]
  rw [sum_comm]

theorem layer_fiber (p n t : ℕ) (f : Ambient s → ℕ) :
    layer s p n (t+1) f = ∑ i : ZMod s, layer s p n t (fun x => f ((label s (s^2),i) + x)) := by
  unfold layer
  simp only [sum_words_succ,val_fiber]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end PhaseRecovery.Switch
#print axioms PhaseRecovery.Switch.label_balance

