import Pilot.PhaseRecovery.Nullity
import Pilot.PhaseRecovery.Backsolve
import Pilot.PhaseRecovery.Verify
import Pilot.PhaseRecovery.Observable

open Finset Matrix Module
namespace PhaseRecovery.LinearPool
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def rhs (V L : Finset G) (T : G → ℕ) (d : ↥(rows V (V \ L))) : ℚ :=
  ((T d.val - C L d.val : ℕ) : ℚ)

def bits (I X : Finset G) (x : ↥I) : ℚ := if x.val ∈ X then 1 else 0

def decode (I L : Finset G) (v : ↥I → ℚ) : Finset G :=
  L ∪ ((I.attach.filter fun i => v i = 1).image Subtype.val)

omit [AddCommGroup G] in
theorem decode_bits (X V L : Finset G) (hx : X ⊆ V) (hl : L ⊆ X) :
    decode (V \ L) L (bits (V \ L) X) = X := by
  ext x
  simp only [decode,mem_union,mem_image,mem_filter,mem_attach,true_and,bits,ite_eq_left_iff,
    zero_ne_one,imp_false,not_not]
  constructor
  · rintro (h|⟨i,hi,rfl⟩)
    · exact hl h
    · exact hi
  · intro h
    by_cases e : x ∈ L
    · exact Or.inl e
    · exact Or.inr ⟨⟨x,mem_sdiff.mpr ⟨hx h,e⟩⟩,h,rfl⟩

theorem matrix_eq (X V L : Finset G) (hx : X ⊆ V) (hl : L ⊆ X) :
    design V L *ᵥ bits (V \ L) X = rhs V L (C X) := by
  funext d
  have h := linear X V L hx hl d.val (mem_sdiff.mp d.property).2
  have h' : C X d.val - C L d.val =
      ∑ x ∈ V \ L, column L x d.val * (if x ∈ X then 1 else 0) := by omega
  simp only [rhs,h',Nat.cast_sum,Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Matrix.mulVec,dotProduct,design,Matrix.of_apply,bits]
  symm
  exact sum_subtype (V \ L) (fun _ => Iff.rfl) (fun x => (column L x d.val : ℚ) * (if x ∈ X then 1 else 0))

noncomputable def poolList (V : Finset G) (T : G → ℕ) (B : ℕ) : Finset (Finset G) := by
  classical
  let L := forced V T
  exact if finrank ℚ (LinearMap.ker (design V L).mulVecLin) ≤ B then
    ((candidates (design V L) (rhs V L T)).filter fun v => ∀ i, v i = 0 ∨ v i = 1).image
      (decode (V \ L) L) else ∅

theorem poolList_card (V : Finset G) (T : G → ℕ) (B : ℕ) : (poolList V T B).card ≤ 2^B := by
  classical
  unfold poolList
  dsimp only
  split
  · rename_i h
    exact card_image_le.trans ((card_filter_le _ _).trans ((candidates_card _ _).trans
      (Nat.pow_le_pow_right (by decide) h)))
  · simp

theorem poolList_complete (X V : Finset G) (hx : X ⊆ V) (hn : 2 ≤ X.card) (k : ℕ)
    (hk : V.card ≤ X.card + k) :
    X ∈ poolList V (C X) (budget X.card (cap X.card k (E X)) (E X)) := by
  classical
  let L := forced V (C X)
  have hl := forced_sub X V hx
  have hb (i : ↥(V \ L)) : bits (V \ L) X i = 0 ∨ bits (V \ L) X i = 1 := by
    unfold bits
    split <;> simp
  unfold poolList
  dsimp only
  rw [if_pos (prop_4_2 X V hx hn k hk)]
  exact mem_image.mpr ⟨bits (V \ L) X,mem_filter.mpr
    ⟨candidates_complete _ _ _ (matrix_eq X V L hx hl) hb,hb⟩,decode_bits X V L hx hl⟩

def poolSlack (X : Finset G) := (2*H X + E X) / (X.card * (X.card-1))

theorem pool_witness (X : Finset G) (hn : 3 ≤ X.card) :
    ∃ q ∈ supp X, ∃ r ∈ supp X, ∃ a : G,
      X.image (fun x => a+x) ⊆ candidatePool (supp X) q r ∧
      (candidatePool (supp X) q r).card ≤ X.card + poolSlack X := by
  obtain ⟨a,ha,b,hb,c,hc,_,hs⟩ := good_anchors_H X hn
  refine ⟨b-a,pair_diff ha hb,c-a,pair_diff ha hc,-a,?_⟩
  rw [pool_normalize,card_image_of_injective _ (add_right_injective (-a))]
  refine ⟨image_mono (f := fun x => -a+x) (pool_contains ha hb hc),?_⟩
  have h : excess X a b c ≤ poolSlack X := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega : 0 < X.card) (by omega : 0 < X.card-1))).mpr
    rw [mul_comm]
    exact hs
  unfold excess at h
  omega

noncomputable def trialSets (S : Finset G) (T : G → ℕ) (k B : ℕ) :=
  (S.image fun d => ({0,d} : Finset G)) ∪
    ((S ×ˢ S).biUnion fun p =>
      let V := candidatePool S p.1 p.2
      if T 0 ≤ V.card ∧ V.card ≤ T 0 + k then poolList V T B else ∅)

noncomputable def enumerate (S : Finset G) (T : G → ℕ) (k B : ℕ) :=
  (trialSets S T k B).filter fun Y => verify S T Y = true

theorem trialSets_card (S : Finset G) (T : G → ℕ) (k B : ℕ) :
    (trialSets S T k B).card ≤ S.card + S.card^2 * 2^B := by
  unfold trialSets
  refine (card_union_le _ _).trans (Nat.add_le_add card_image_le ?_)
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _p ∈ S ×ˢ S, 2^B := by
      apply sum_le_sum
      intro p _
      dsimp only
      split
      · exact poolList_card _ _ _
      · simp
    _ = _ := by rw [sum_const,smul_eq_mul,card_product,pow_two]

theorem enumerate_sound (X Y : Finset G) (k B : ℕ) (hy : Y ∈ enumerate (supp X) (C X) k B) :
    C X = C Y := (verify_iff X Y).mp (mem_filter.mp hy).2

theorem enumerate_covers (X : Finset G) (hx : X.Nonempty) :
    ∃ a : G, X.image (fun x => a+x) ∈ enumerate (supp X) (C X) (poolSlack X)
      (budget X.card (cap X.card (poolSlack X) (E X)) (E X)) := by
  have h0 : C X 0 = X.card := by unfold C; rw [filter_true_of_mem (fun y hy => by simpa using hy)]
  suffices ∃ a : G, X.image (fun x => a+x) ∈ trialSets (supp X) (C X) (poolSlack X)
      (budget X.card (cap X.card (poolSlack X) (E X)) (E X)) by
    obtain ⟨a,ha⟩ := this
    exact ⟨a,mem_filter.mpr ⟨ha,(verify_iff _ _).mpr (C_shift X a).symm⟩⟩
  by_cases hn : X.card ≤ 2
  · obtain ⟨a,ha⟩ := hx
    have aux (b : G) (hb : b ∈ X) (he : X = {a,b}) :
        X.image (fun x => -a+x) ∈ ((supp X).image fun d => ({0,d} : Finset G)) := by
      refine mem_image.mpr ⟨b-a,pair_diff ha hb,?_⟩
      rw [he,image_insert,image_singleton,neg_add_cancel,show -a+b=b-a by abel]
    refine ⟨-a,mem_union_left _ ?_⟩
    rcases (X.erase a).eq_empty_or_nonempty with he|⟨b,hb⟩
    · apply aux a ha
      rw [insert_eq_of_mem (mem_singleton_self a)]
      simpa [he] using (insert_erase ha).symm
    · obtain ⟨hne,hb⟩ := mem_erase.mp hb
      apply aux b hb
      symm
      apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
      simpa [hne.symm] using hn
  obtain ⟨q,hq,r,hr,a,hs,hk⟩ := pool_witness X (by omega)
  refine ⟨a,mem_union_right _ (mem_biUnion.mpr ⟨(q,r),mem_product.mpr ⟨hq,hr⟩,?_⟩)⟩
  dsimp only
  let Y := X.image (fun x => a+x)
  have hcard : Y.card = X.card := card_image_of_injective _ (add_right_injective a)
  have hle : X.card ≤ (candidatePool (supp X) q r).card := hcard.symm.le.trans (card_le_card hs)
  rw [h0,if_pos ⟨hle,hk⟩]
  have hh := poolList_complete Y _ hs (by omega) (poolSlack X) (by rw [hcard]; exact hk)
  rw [hcard,E_congr (C_shift X a),C_shift X a] at hh
  exact hh


def freeBudget (X : Finset G) := budget X.card (cap X.card (poolSlack X) (E X)) (E X)

/-- The same finite list works for every realization of a nonempty input table. -/
theorem enumeration_16B (X : Finset G) (hx : X.Nonempty) :
    let Y := enumerate (supp X) (C X) (poolSlack X) (freeBudget X)
    (∀ Z ∈ Y, C X = C Z) ∧
    (∀ Z : Finset G, C X = C Z → ∃ a : G, Z.image (fun z => a+z) ∈ Y) ∧
    Y.card ≤ (supp X).card + (supp X).card^2 * 2^freeBudget X := by
  refine ⟨fun Z hz => enumerate_sound X Z _ _ hz,?_,(card_filter_le _ _).trans (trialSets_card _ _ _ _)⟩
  intro Z hz
  have hs : supp Z = supp X := by
    ext d
    rw [diff_mem_iff,diff_mem_iff,hz]
  have hzero (W : Finset G) : C W 0 = W.card := by
    unfold C
    rw [filter_true_of_mem (fun y hy => by simpa using hy)]
  have hc : Z.card = X.card := by rw [← hzero,← hzero X,hz]
  have hne : Z.Nonempty := card_pos.mp (hc.symm ▸ card_pos.mpr hx : 0 < Z.card)
  have hh := enumerate_covers Z hne
  unfold poolSlack at hh
  rw [hs,← hz,hc,← E_congr hz,← H_congr hz] at hh
  exact hh

end PhaseRecovery.LinearPool
#print axioms PhaseRecovery.LinearPool.enumeration_16B
