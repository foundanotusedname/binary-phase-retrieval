import Pilot.PhaseRecovery.RectEnergy
import Pilot.PhaseRecovery.LinearPool
import Pilot.PhaseRecovery.Distance

open Finset
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def rows (V I : Finset G) := supp V \ supp I

def gram (D L : Finset G) (x y : G) : ℕ := ∑ d ∈ D, column L x d * column L y d

private theorem sub_supp {V : Finset G} {x y : G} (hx : x ∈ V) (hy : y ∈ V) :
    y-x ∈ supp V := mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

private theorem rev_supp {V : Finset G} {x y : G} (h : y-x ∈ supp V) : x-y ∈ supp V := by
  obtain ⟨⟨a,b⟩,hp,he⟩ := mem_image.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  change b-a=y-x at he
  rw [← neg_sub y x,← he,neg_sub]
  exact sub_supp hb ha

theorem column_sum (V I L : Finset G) (x : G) (hx : x ∈ V) (hl : L ⊆ V) :
    ∑ d ∈ rows V I, column L x d = 2 * (L.card - (Rectangle.lost I L x).card) := by
  let A := L \ Rectangle.lost I L x
  have ha (y : G) : y ∈ A ↔ y ∈ L ∧ y-x ∉ supp I := by
    simp only [A,Rectangle.lost,mem_sdiff,mem_filter]
    tauto
  have hc : A.card = L.card - (Rectangle.lost I L x).card := card_sdiff (show Rectangle.lost I L x ⊆ L from filter_subset _ _)
  have hp : ((rows V I).filter fun d => x+d ∈ L).card = A.card := by
    apply card_bij (fun d _ => x+d)
    · intro d hd
      obtain ⟨hm,hy⟩ := mem_filter.mp hd
      exact (ha _).mpr ⟨hy,by simpa using (mem_sdiff.mp hm).2⟩
    · exact fun _ _ _ _ h => add_left_cancel h
    · intro y hy
      obtain ⟨h,h'⟩ := (ha _).mp hy
      exact ⟨y-x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨sub_supp hx (hl h),h'⟩,by simpa⟩,by simp⟩
  have hm : ((rows V I).filter fun d => x-d ∈ L).card = A.card := by
    apply card_bij (fun d _ => x-d)
    · intro d hd
      obtain ⟨hr,hy⟩ := mem_filter.mp hd
      refine (ha _).mpr ⟨hy,fun h => (mem_sdiff.mp hr).2 ?_⟩
      simpa using rev_supp h
    · exact fun _ _ _ _ h => sub_right_inj.mp h
    · intro y hy
      obtain ⟨h,h'⟩ := (ha _).mp hy
      exact ⟨x-y,mem_filter.mpr ⟨mem_sdiff.mpr ⟨sub_supp (hl h) hx,fun t => h' (rev_supp t)⟩,
        by simpa⟩,by simp⟩
  simp only [column,sum_add_distrib,← card_filter,hp,hm,hc,two_mul]

theorem diagonal (X V L : Finset G) (hx : X ⊆ V) (hl : L ⊆ X) {w : ℕ}
    (hw : (V \ L).card ≤ w) (h₁ : 8*w ≤ X.card)
    (h₂ : 256*w^4*(E X+2*w^3) < X.card^4) (x : G) (h : x ∈ V \ L) :
    X.card < gram (rows V (V \ L)) L x x := by
  let I := V \ L
  have ht : 4*(Rectangle.lost I L x).card < X.card := by
    apply lt_of_pow_lt_pow_left' 4
    rw [mul_pow]
    calc
      _ ≤ 4^4 * (I.card^4 * (E X + 2*I.card^3)) := Nat.mul_le_mul_left _ (Rectangle.row_loss I L X x hl)
      _ ≤ 4^4 * (w^4 * (E X + 2*w^3)) := by gcongr
      _ < _ := by norm_num [mul_assoc] at h₂ ⊢; exact h₂
  have hcard : (V \ L).card = V.card - L.card := card_sdiff (hl.trans hx)
  have hn := card_le_card hx
  refine lt_of_lt_of_le ?_ (show ∑ d ∈ rows V I, column L x d ≤ gram (rows V I) L x x from
    sum_le_sum fun d _ => Nat.le_mul_self _)
  rw [column_sum V I L x (mem_sdiff.mp h).1 (hl.trans hx)]
  omega

private theorem same (D L X : Finset G) (hl : L ⊆ X) (x y : G) (f : G → G)
    (hf : Function.Injective f) :
    (∑ d ∈ D, (if x+f d ∈ L then 1 else 0) * (if y+f d ∈ L then 1 else 0)) ≤ C X (y-x) := by
  simp only [ite_mul,one_mul,zero_mul,← sum_filter, sum_const, smul_eq_mul,mul_one]
  apply card_le_card_of_injOn (fun d => x+f d)
  · intro d h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hl (mem_filter.mp h₁).2,by rw [show x+f d+(y-x) = y+f d by abel]; exact hl h₂⟩
  · exact fun _ _ _ _ h => hf (add_left_cancel h)

private theorem cross (D L X : Finset G) (hl : L ⊆ X) (x y : G) (f : G → G)
    (hf : Function.Injective f) :
    (∑ d ∈ D, (if x+f d ∈ L then 1 else 0) * (if y+ -f d ∈ L then 1 else 0)) ≤
      (sumStarts X (x+y)).card := by
  simp only [ite_mul,one_mul,zero_mul,← sum_filter, sum_const, smul_eq_mul,mul_one]
  apply card_le_card_of_injOn (fun d => x+f d)
  · intro d h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hl (mem_filter.mp h₁).2,by rw [show x+y-(x+f d) = y+ -f d by abel]; exact hl h₂⟩
  · exact fun _ _ _ _ h => hf (add_left_cancel h)

theorem off_diagonal (D L X : Finset G) (hl : L ⊆ X) (x y : G) :
    gram D L x y ≤ 2*C X (y-x)+2*(sumStarts X (x+y)).card := by
  have a := same D L X hl x y id Function.injective_id
  have b := same D L X hl x y Neg.neg neg_injective
  have c := cross D L X hl x y id Function.injective_id
  have e := cross D L X hl x y Neg.neg neg_injective
  simp only [gram,column,add_mul,mul_add,sum_add_distrib,sub_eq_add_neg,id_eq,neg_neg] at *
  omega

theorem gram_row (D L X I : Finset G) (hl : L ⊆ X) (x : G) :
    ∑ y ∈ I.erase x, (gram D L x y)^2 ≤ 80*I.card + 32*E X := by
  have hd := Distance.diff_excess_sq X (I.erase x) x (by simp)
  have hs := Distance.sum_excess_sq X (I.erase x) x
  calc
    _ ≤ ∑ y ∈ I.erase x, (80 + 16*(C X (y-x)-1)^2 + 16*((sumStarts X (x+y)).card-2)^2) := by
      apply sum_le_sum
      intro y _
      have h := off_diagonal D L X hl x y
      generalize C X (y-x) = a, (sumStarts X (x+y)).card = b at *
      have u : a ≤ 1 + (a-1) := by omega
      have v : b ≤ 2 + (b-2) := by omega
      have i : (gram D L x y)^2 ≤ (2*a+2*b)^2 := Nat.pow_le_pow_left h _
      have j : a^2 ≤ (1+(a-1))^2 := Nat.pow_le_pow_left u _
      have k : b^2 ≤ (2+(b-2))^2 := Nat.pow_le_pow_left v _
      nlinarith [sq_nonneg ((a:ℤ)-b),sq_nonneg (((a-1:ℕ):ℤ)-1),sq_nonneg (((b-2:ℕ):ℤ)-2)]
    _ ≤ _ := by
      simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul]
      have := card_le_card (erase_subset x I)
      omega

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.diagonal
#print axioms PhaseRecovery.LinearPool.gram_row


